%/include ../wlib/wombat.wh
%/include ast.wh
%/include lexer.wh
%/include operator.wh
%/include parser.wh
%/include codegen_c.wh
%/include typecheck.wh

# compiler_w/wombat_c.w -- Self-Hosted Wombat4 Native Compiler (Stage 1 / Stage 2 / Stage 3)
#
# Usage:
#   wombat_c check   <wlib_dir> <input.w>
#   wombat_c emit-c  <wlib_dir> <input.w> <output.c>
#   wombat_c build-c <wlib_dir> <runtime_dir> <input.w> <output_bin>
#
# Bootstrap fixed-point sequence:
#   Stage 0 (Python): python3 src/wombat.py compiler_w/wombat_c.w --build-c -o stage1
#   Stage 1 (Native): ./stage1 build-c wlib runtime compiler_w/wombat_c.w stage2
#   Stage 2 (Native): ./stage2 emit-c  wlib compiler_w/wombat_c.w stage3.c
#   Verify fixed point: diff -u stage2.c stage3.c  (0 bytes diff!)

`args = cliArgs();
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

`ok = ({ : mode = "check"; args.length >= 3;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   `ast = parseFile(wlibDir, inFile);
   `rep = runStaticCheck(ast);
   ({ : rep.ok = Bool.true;
      `promStr = ({ : rep.promotedPure.length > 0; " | promoted-pure: " + strJoin(", ", rep.promotedPure) } ~ { : "" })(unit);
      print("[wombat-c] check OK (" + toString(rep.universeCount) + " universe vars" + promStr + ")");
      Bool.true
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "emit-c"; args.length >= 4;
   `wlibDir = args.at(1);
   `inFile = args.at(2);
   `outC = args.at(3);
   `ast = parseFile(wlibDir, inFile);
   `rep = runStaticCheck(ast);
   ({ : rep.ok = Bool.true;
      `cSrc = emitProgram(ast);
      writeFile(outC, cSrc);
      Bool.true
    } ~ { : Bool.false })(unit)
 } ~
 { : mode = "build-c"; args.length >= 5;
   `wlibDir = args.at(1);
   `rtDir = args.at(2);
   `inFile = args.at(3);
   `outBin = args.at(4);
   `outC = outBin + ".c";
   `ast = parseFile(wlibDir, inFile);
   `rep = runStaticCheck(ast);
   ({ : rep.ok = Bool.true;
      `cSrc = emitProgram(ast);
      writeFile(outC, cSrc);
      `rc = runCmd([
        "cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
        "-I" + rtDir, outC, pathJoin(rtDir, "wombat_rt.c"), "-lm", "-o", outBin
      ]);
      ({ : rc = 0; print("[wombat-c] OK -> " + outBin); Bool.true } ~
       { : eprint("[wombat-c] C compilation failed with exit code " + toString(rc)); Bool.false })(unit)
    } ~ { : Bool.false })(unit)
 } ~
 { :
   eprint("Usage:\n  wombat_c check   <wlib_dir> <input.w>\n  wombat_c emit-c  <wlib_dir> <input.w> <output.c>\n  wombat_c build-c <wlib_dir> <runtime_dir> <input.w> <output_bin>");
   Bool.false
 })(unit);

ok = Bool.true;
unit
