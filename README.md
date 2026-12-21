# Proving the torus loops commute in AnTT for VS Code

I want to show that going east then north around the torus gives the same path as going north then east. Both routes slide onto the same diagonal.

```
slide₁ : east_first  ≡ diagonal
slide₂ : north_first ≡ diagonal
```

I use **+ hcom** to make `diagonal i` the cap, compose from `1 → 0`, and hold both endpoints at `point`. **Net** unfolds the box. The cap sits in the middle and the goal supplies the outer edges.

![VS Code with two open hcom tubes. The unfolded net places east_first on the left, diagonal in the center, and north_first on the right.](screenshots/hcom-net.png)

**Both holes have type `T²`.** Click a side to jump to its hole, then choose **Face**. The squares keep their orientation from the net. Follow the `k` arrows from the outside in.

<a href="screenshots/east-first.png"><img width="49%" alt="Left tube, j = 0. Increasing k takes east_first i to diagonal i, with both endpoints fixed at point." src="screenshots/east-first.png"></a> <a href="screenshots/north-first.png"><img width="49%" alt="Right tube, j = 1. Increasing k takes north_first i to diagonal i, with both endpoints fixed at point." src="screenshots/north-first.png"></a>

With the left hole open, AnTT can only [partially check `slide₁ k i` on the right](screenshots/partial-check.png). You can already rule it out. At `k = 0` it gives `east_first i`, and the right edge requires `north_first i`.

Once `slide₁ k i` goes on the left, [AnTT reports that mismatch](screenshots/wrong-slide.png). Replacing the right side with [`slide₂ k i`](screenshots/right-slide.png) finishes [the proof](src/Loops.antt#L13-L31).

<details>
<summary>How each half of a pair inherits its own boundary</summary>

In the [round trip for `T² ≃ S¹ × S¹`](src/Torus.antt#L27-L39), **Refine** splits the pair. Each hole inherits its own boundary. The first needs `loop i` on the highlighted face. The second needs `base` there.

![The first circle goal in VS Code with the top face of the boundary cube highlighted. Its label says j = 1 maps to loop i.](screenshots/cube.png)

Click the highlighted face to [slice at `j = 1`](screenshots/slice.png). AnTT recomputes the four edges. The long `k = 0` expression reduces to `loop i`, matching `k = 1`. Both ends of `i` reduce to `base`. The proof stays unchanged.

</details>

### Try it in VS Code

[Set up the extension](https://github.com/mmcqd/rattle/blob/27e5786e6d4ac2db1149348dc5baea6801ce8bad/antt/editors/vscode/README.md#try-it) from [PR #3](https://github.com/mmcqd/rattle/pull/3). Unpack [this example project](https://github.com/mmcqd/rattle/archive/refs/heads/media/antt-vscode.zip) inside `antt/`, next to `lib/`. In [Loops.antt](src/Loops.antt#L25-L31), replace the entire `hcom` expression after `λ j i.` with `{! diagonal i !}`. Choose **+ hcom**, then **1 → 0**. Fill both `i` sides with `point`, using **Refine** to commit each term. Open **Net**.
