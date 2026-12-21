%/include ../wlib/wombat.wh
%/include ast.wh
%/include lexer.wh

# compiler_w/lex_cli.w -- Standalone Self-Hosted Wombat4 Lexer CLI!
# Build to native binary with:
#   python3 src/wombat.py compiler_w/lex_cli.w --build-c -o /tmp/wombat_lex
# Run:
#   /tmp/wombat_lex <wlib_dir> <file.w>

`args = cliArgs();
`wlibDir = args.at(0);
`targetFile = args.at(1);
`toks = lexFile(wlibDir, targetFile);
for `t in toks do
  print(t.tType + "\t" + t.text)
od;
unit
