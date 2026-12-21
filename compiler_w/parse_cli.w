%/include ../wlib/wombat.wh
%/include ast.wh
%/include lexer.wh
%/include operator.wh
%/include parser.wh

# compiler_w/parse_cli.w -- Standalone Self-Hosted Wombat4 Parser CLI!
# Build to native binary with:
#   python3 src/wombat.py compiler_w/parse_cli.w --build-c -o /tmp/wombat_parse
# Run:
#   /tmp/wombat_parse <wlib_dir> <file.w>

`args = cliArgs();
`wlibDir = args.at(0);
`targetFile = args.at(1);
`ast = parseFile(wlibDir, targetFile);
print(astToString(ast));
unit
