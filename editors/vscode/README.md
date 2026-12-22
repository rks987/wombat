# Wombat4 VS Code Extension

Provides syntax highlighting, auto-closing brackets (`< : >`, `{ : }`, `⟨ ⟩`, `{% %}`), and live Language Server Protocol (LSP) integration powered by the pure-native zero-Python `build/wombat_c lsp` binary.

## Features
- **Live Precedence & Bracketing Diagnostics (`W001..W006`):** catches missing semicolons fusing lines, whitespace-vs-precedence traps (`1+2 × 3`), `[Next]_vars(s, s')` subscript calls, unparenthesized mixed connectives, modal prefix traps (`□% A Implies% B`), and infix `|` traps (`x | f + 1`), each with 1-click Quick Fixes.
- **Hover Parse Preview & Type/Proof Status:** shows exact `Parsed as: (...)` grouping, operator precedence, binding info, Topos size, proof status, and Mini-TLC TLA+ results.
- **Ghost Parentheses Inlay Hints:** toggleable via `"wombat.inlayHints.ghostParens": true`.
- **Go-to-Definition & Outline:** jumps to local bindings, `.field` declarations, and imported `.wh` modules.
- **Unicode Math & TLA+ Snippets:** type `\box` (`□%`), `\dia` (`◇%`), `\evalw` (`◇□%`), `\alwev` (`□◇%`), `\leadsto` (`↝%`), `\evil` (`🕱=>>`), `\forall` (`∀%`), `\exists1` (`∃!%`), `\top` (`⊤`), `\bot` (`⊥`).

## Setup (Local Dev / Sideload)

First build the native Wombat4 binary (`make bootstrap` from the repo root), then:

```bash
cd editors/vscode
npm install
```

Then either:
- Open `editors/vscode` in VS Code and press **F5** to launch an Extension Development Host, or
- Symlink into your VS Code extensions folder:
  ```bash
  ln -s "$(pwd)" ~/.vscode/extensions/wombatlang.wombat4-0.1.0
  ```
  and reload VS Code.
