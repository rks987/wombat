%/include ../wlib/wombat.wh
%/include ../wlib/std/json.wh
%/include ast.wh
%/include lexer.wh
%/include operator.wh
%/include parser.wh
%/include codegen_c.wh
%/include totality.wh
%/include typecheck.wh
%/include lint.wh
%/include proof_core.wh
%/include proof.wh
%/include tla.wh
%/include laws.wh
%/include lsp.wh
%/include lit.wh

# compiler_w/wombat_c.w -- Self-Hosted Wombat4 Native Compiler, Prover, Model Checker, LSP & Literate PDF
#
# Usage (optional repeatable `-I <dir>` include/import search paths anywhere):
#   wombat_c [-I <dir>]... check         <wlib_dir> <input.w>
#   wombat_c [-I <dir>]... lint          <wlib_dir> <input.w>
#   wombat_c [-I <dir>]... check-proofs  <wlib_dir> <input.w>
#   wombat_c [-I <dir>]... strict-proofs <wlib_dir> <input.w>
#   wombat_c [-I <dir>]... check-tla     <wlib_dir> <input.w>
#   wombat_c [-I <dir>]... verify-laws   <wlib_dir> <laws_dir | laws.wh proof.w>
#   wombat_c [-I <dir>]... lsp           [wlib_dir]
#   wombat_c [-I <dir>]... tex           <wlib_dir> <runtime_dir> <input.w> <output.tex>
#   wombat_c [-I <dir>]... literate      <wlib_dir> <runtime_dir> <input.w> <output.pdf> [output.tex]
#   wombat_c [-I <dir>]... emit-c        <wlib_dir> <input.w> <output.c>
#   wombat_c [-I <dir>]... build-c       <wlib_dir> <runtime_dir> <input.w> <output_bin>
#
# Bootstrap fixed-point sequence:
#   Stage 0 (Python): python3 src/wombat.py compiler_w/wombat_c.w --build-c -o stage1
#   Stage 1 (Native): ./stage1 build-c wlib runtime compiler_w/wombat_c.w stage2
#   Stage 2 (Native): ./stage2 emit-c  wlib compiler_w/wombat_c.w stage3.c
#   Verify fixed point: diff -u stage2.c stage3.c  (0 bytes diff!)

`rawArgs = cliArgs();
`argsRef = local List(String) [];
`ai = local Nat 0;
`parseCliFlags = { :
  ({ : ai.get < rawArgs.length;
     `a = rawArgs.at(ai.get);
     ({ : a = "-I"; ai.get + 1 < rawArgs.length;
        LEX_INCLUDE_PATHS := listAppend(LEX_INCLUDE_PATHS.get, pathAbs(rawArgs.at(ai.get + 1)));
        ai +:= 2; parseCliFlags()
      } ~
      { : startsWith(a, "-I") = Bool.true; a.length > 2;
        LEX_INCLUDE_PATHS := listAppend(LEX_INCLUDE_PATHS.get, pathAbs(strSlice(a, 2, a.length)));
        ai +:= 1; parseCliFlags()
      } ~
      { :
        argsRef := listAppend(argsRef.get, a);
        ai +:= 1; parseCliFlags()
      })(unit)
   } ~ { : unit })(unit)
};
parseCliFlags();
`args = argsRef.get;
`mode = ({ : args.length > 0; args.at(0) } ~ { : "" })(unit);

`runStaticCheck = { Any`ast ~>> CheckReport :
  `rep = typeCheckAst(ast);
  ({ : rep.ok = Bool.false;
     for `err in rep.errors do
       eprint("[wombat-c] typecheck error: " + err)
     od
   } ~ { : unit })(unit);
  rep
};

`parseCliSource = { String`wlibDir * String`inFile * String`src ~>> (Bool * Any) :
  (`ok, `ast, `err) = parseSourceResult(wlibDir, inFile, src);
  ({ : ok = Bool.true; (Bool.true, ast) } ~
   { :
     `loc = ({ : err.file.length > 0; err.file + ":" + toString(err.line) + ":" + toString(err.col) } ~
             { : inFile + ":" + toString(err.line) + ":" + toString(err.col) })(unit);
     eprint("[wombat-c] syntax error at " + loc + ": " + err.msg);
     (Bool.false, unit)
   })(unit)
};

`parseCliFile = { String`wlibDir * String`inFile ~>> (Bool * Any) :
  `abs = pathAbs(inFile);
  ({ : fileExists(abs) = Bool.false;
     eprint("[wombat-c] file not found: " + inFile);
     (Bool.false, unit)
   } ~
   { : parseCliSource(wlibDir, abs, readFile(abs)) })(unit)
};

`ok = ({ : mode = "check"; args.length >= 3;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   (`pOk, `ast) = parseCliFile(wlibDir, inFile);
   ({ : pOk = Bool.true;
      `rep = runStaticCheck(ast);
      ({ : rep.ok = Bool.true;
         `promStr = ({ : rep.promotedPure.length > 0; " | promoted-pure: " + strJoin(", ", rep.promotedPure) } ~ { : "" })(unit);
         `totStr = ({ : rep.totalVerified.length > 0; " | total-verified: " + toString(rep.totalVerified.length) } ~ { : "" })(unit);
         print("[wombat-c] check OK (" + toString(rep.universeCount) + " universe vars" + totStr + promStr + ")");
         Bool.true
       } ~ { : Bool.false })(unit)
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "lint"; args.length >= 3;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   `abs = pathAbs(inFile);
   ({ : fileExists(abs) = Bool.false; eprint("[wombat-c] file not found: " + inFile); Bool.false } ~
    { :
      `src = readFile(abs);
      (`pOk, `ast) = parseCliSource(wlibDir, abs, src);
      ({ : pOk = Bool.true;
         `diags = lintAst(ast, abs, src);
         ({ : diags.length = 0;
            print("[lint] OK (0 precedence/bracketing warnings)");
            Bool.true
          } ~
          { :
            for `d in diags do
              print(lintDiagDisplay(d))
            od;
            Bool.false
          })(unit)
       } ~ { : Bool.false })(unit)
    })(unit)
 } ~
 { : ({ : mode = "check-proofs"; Bool.true } ~ { : mode = "strict-proofs"; Bool.true } ~ { : Bool.false })(unit) = Bool.true; args.length >= 3;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   (`pOk, `ast) = parseCliFile(wlibDir, inFile);
   ({ : pOk = Bool.true;
      `rep = checkAstProofs(ast);
      `nTotal = rep.theorems.length;
      `nComp = local Nat 0;
      for `t in rep.theorems do
        ({ : t.complete = Bool.true; nComp +:= 1 } ~ { : unit })(unit)
      od;
      ({ : rep.ok = Bool.false;
         for `e in rep.errors do
           eprint("[proofs] ERROR: " + e)
         od;
         Bool.false
       } ~
       { :
         print("[proofs] OK (" + toString(nComp.get) + "/" + toString(nTotal) + " theorems complete, " + toString(rep.holes.length) + " $TBS hole(s))");
         ({ : mode = "strict-proofs"; rep.holes.length > 0;
            for `h in rep.holes do
              eprint("[proofs] HOLE in " + h.theorem + " (" + h.location + "): " + h.expected)
            od;
            Bool.false
          } ~ { : Bool.true })(unit)
       })(unit)
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "check-tla"; args.length >= 3;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   (`pOk, `ast) = parseCliFile(wlibDir, inFile);
   ({ : pOk = Bool.true;
      `rep = checkTlaAst(ast, 20000);
      for `e in rep.errors do
        eprint("[tla] ERROR: " + e)
      od;
      for `r in rep.results do
        ({ : r.ok = Bool.true;
           print("[tla] OK " + r.propertyName + " : " + r.formula + " — " + r.message)
         } ~
         { :
           eprint("[tla] FAIL " + r.propertyName + " : " + r.formula + " — " + r.message);
           ({ : r.counterexampleStem.length > 0;
              `stemParts = local List(String) [];
              for `st in r.counterexampleStem do stemParts := listAppend(stemParts.get, tlaStateDisplay(st)) od;
              eprint("  stem:  " + strJoin(" -> ", stemParts.get))
            } ~ { : unit })(unit);
           ({ : r.counterexampleCycle.length > 0;
              `cycParts = local List(String) [];
              for `st in r.counterexampleCycle do cycParts := listAppend(cycParts.get, tlaStateDisplay(st)) od;
              eprint("  cycle: " + strJoin(" -> ", cycParts.get))
            } ~ { : unit })(unit)
         })(unit)
      od;
      rep.ok
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "verify-laws"; args.length >= 3;
   `wlibDir = args.at(1);
   (`rOk, `lf, `pf, `rErr) = ({ : args.length >= 4;
     (Bool.true, args.at(2), args.at(3), "")
    } ~
    { : resolveLawsDir(args.at(2)) })(unit);
   ({ : rOk = Bool.false;
      eprint("[laws] ERROR: " + rErr);
      Bool.false
    } ~
    { :
      `rep = verifyLawsFiles(wlibDir, lf, pf);
      for `it in rep.items do
        ({ : it.status = "PASS";
           print("[laws] PASS [" + it.kind + "] " + it.name + " — " + it.detail)
         } ~
         { :
           eprint("[laws] " + it.status + " [" + it.kind + "] " + it.name + " — " + it.detail)
         })(unit)
      od;
      for `e in rep.errors do
        eprint("[laws] ERROR: " + e)
      od;
      ({ : rep.ok = Bool.true;
         print("[laws] OK (" + toString(rep.items.length) + "/" + toString(rep.items.length) + " laws verified, 0 $TBS holes)");
         Bool.true
       } ~ { : Bool.false })(unit)
    })(unit)
 } ~
 { : mode = "lsp";
   `wlibDir = ({ : args.length >= 2; args.at(1) } ~ { : "wlib" })(unit);
   runLspServer(wlibDir);
   Bool.true
 } ~
 { : mode = "tex"; args.length >= 5;
   `wlibDir = args.at(1);
   `rtDir = args.at(2);
   `inFile = args.at(3);
   `outTex = args.at(4);
   renderLiterateFile(wlibDir, rtDir, inFile, outTex, "")
 } ~
 { : mode = "literate"; args.length >= 5;
   `wlibDir = args.at(1);
   `rtDir = args.at(2);
   `inFile = args.at(3);
   `outPdf = args.at(4);
   `outTex = ({ : args.length >= 6; args.at(5) } ~ { : "" })(unit);
   renderLiterateFile(wlibDir, rtDir, inFile, outTex, outPdf)
 } ~
 { : mode = "emit-c"; args.length >= 4;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   `outC = args.at(3);
   LEX_AUTO_SCIW := Bool.true;
   (`pOk, `ast) = parseCliFile(wlibDir, inFile);
   ({ : pOk = Bool.true;
      `rep = runStaticCheck(ast);
      ({ : rep.ok = Bool.true;
         `cSrc = emitProgram(ast);
         writeFile(outC, cSrc);
         Bool.true
       } ~ { : Bool.false })(unit)
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "build-c"; args.length >= 5;
   `wlibDir = args.at(1);
   `rtDir = args.at(2);
   `inFile = args.at(3);
   `outBin = args.at(4);
   `outC = outBin + ".c";
   LEX_AUTO_SCIW := Bool.true;
   (`pOk, `ast) = parseCliFile(wlibDir, inFile);
   ({ : pOk = Bool.true;
      `rep = runStaticCheck(ast);
      ({ : rep.ok = Bool.true;
         `cSrc = emitProgram(ast);
         writeFile(outC, cSrc);
         `rc = runCmd([
           "cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-pthread",
           "-I" + rtDir, outC, pathJoin(rtDir, "wombat_rt.c"), "-lm", "-o", outBin
         ]);
         ({ : rc = 0; print("[wombat-c] OK -> " + outBin); Bool.true } ~
          { : eprint("[wombat-c] C compilation failed with exit code " + toString(rc)); Bool.false })(unit)
       } ~ { : Bool.false })(unit)
    } ~ { : Bool.false })(unit)
 } ~
 { :
   eprint("Usage (optional repeatable -I <dir> include paths):\n  wombat_c check         <wlib_dir> <input.w>\n  wombat_c lint          <wlib_dir> <input.w>\n  wombat_c check-proofs  <wlib_dir> <input.w>\n  wombat_c strict-proofs <wlib_dir> <input.w>\n  wombat_c check-tla     <wlib_dir> <input.w>\n  wombat_c verify-laws   <wlib_dir> <laws_dir | laws.wh proof.w>\n  wombat_c lsp           [wlib_dir]\n  wombat_c tex           <wlib_dir> <runtime_dir> <input.w> <output.tex>\n  wombat_c literate      <wlib_dir> <runtime_dir> <input.w> <output.pdf> [output.tex]\n  wombat_c emit-c        <wlib_dir> <input.w> <output.c>\n  wombat_c build-c       <wlib_dir> <runtime_dir> <input.w> <output_bin>");
   Bool.false
 })(unit);

ok = Bool.true;
unit
