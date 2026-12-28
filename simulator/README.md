# K₀ simulator

Three interactive pictures of $K_0$ for a general audience, written in Rust and shown in the browser. Texts in Italian and English.

| Picture | What it shows | Source |
|---|---|---|
| Subtraction | pairs $(a,b)$ slide along the diagonals $(a,b)\sim(a+c,b+c)$ and become the integers: $K_0(F)\cong\mathbb Z$ | THM-001 |
| Bricks | $M_n(F)$ cut into $n$ columns: the ring has class $n$, the simple module has class $1$; products get one coordinate per factor; negative coordinates are elements of $K_0$ that are not modules | THM-003, 004, 006, 007 |
| Copies | in each of the two networks shown, two starts reach a common situation iff their classes agree; the answer differs for two networks with equal spectrum | THM-024, EXP-006 |

## Build

```bash
rustup target add wasm32-unknown-unknown
cd simulator
cargo run     # writes dist/k0-simulator.html
cargo test
```

The result is one HTML file that works offline by double click. No crates are used.

Adding `?lang=it` or `?lang=en` to the address sets the language. The page is also at <https://k0lab.com/demo/k-theory/>.

Keys: `1` `2` `3` choose the picture, space presses the main button.

## Structure

| File | Content |
|---|---|
| `src/completion.rs`, `src/semisimple.rs`, `src/forwarding.rs` | the mathematics, exact integers |
| `src/app.rs` | state, actions, animations |
| `src/draw.rs`, `src/text.rs` | pictures (SVG) and texts |
| `src/lib.rs` | interface to the page |
| `src/main.rs`, `web/page.html` | builder of the single file, and its template |

## What is checked, and limits

- Classes of pairs: all pairs with entries up to 8. Coordinates of $M_n(\mathbb F_p)$ and of a column: compared with ranks for $n\le4$, $p\le7$.
- Meetings are found by search, without using $K_0$, and compared with equality in $K_0$ for every pair of starts the page offers (at most 4 copies per node, search up to 60 copies). The counts for small starts equal those of EXP-006.
- These tests check the program. The proofs are in `research/algebraic/`.
- The copies picture is about exact copies, not about people who are informed or convinced (THM-024, Limits).
