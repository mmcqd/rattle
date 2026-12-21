# AnTT for VS Code

## Proving the torus loops commute

I want to show that going east then north around the torus gives the same path as going north then east. Both routes slide onto the same diagonal.

```
slide₁ : east_first  ≡ diagonal
slide₂ : north_first ≡ diagonal
```

I use **+ hcom** to compose from `k = 1` to `k = 0`. In **Net**, the starting face (AnTT’s *cap*) sits in the middle, labeled `diagonal i`. The goal fixes the outer edges. I’ve filled the two constant sides with `point`.

![Two open holes in the proof of commute alongside the unfolded hcom. The diagonal lies between east_first and north_first.](screenshots/hcom-net.png)

**Both holes have type `T²`. Which slide goes on the right?** Click a side to jump to its hole, then choose **Face**. The squares keep their orientation from the net, so both `k` arrows point toward the diagonal.

<img width="49%" alt="Left side at j = 0. The k arrow runs right from east_first i to diagonal i." src="screenshots/east-first.png"> <img width="49%" alt="Right side at j = 1. The k arrow runs left from north_first i to diagonal i." src="screenshots/north-first.png">

Read the rightmost edge. At `k = 0` we need `north_first i`. That rules out `slide₁ k i`, which gives `east_first i` there. We can see why `slide₂` belongs on the right while the left hole still blocks the check.

### Follow the right hole through three edits

**1. Try `slide₁ k i` on the right.** The left hole is still open, so AnTT can only check part of the term.

![AnTT marks the right probe partially checked. The left tube is empty.](screenshots/partial-check.png)

**2. Fill the left hole with `slide₁ k i`.** The right side hasn’t changed. AnTT can now report the mismatch on `j = 1`.

![The probe is refused. AnTT found east_first i on the right and required north_first i.](screenshots/wrong-slide.png)

**3. Change `slide₁` to `slide₂` on the right.** The probe fits. Choose **Refine** to commit `slide₂ k i` and close the last hole.

![AnTT accepts slide₂ k i. The face connects north_first i to diagonal i.](screenshots/right-slide.png)

## See how a pair inherits the boundary of a cube

In the round trip for `T² ≃ S¹ × S¹`, **Refine** splits a pair into two holes of type `S¹`. On the highlighted face, `j = 1`, the pair must be `(loop i, base)`. The first hole inherits `loop i` and the second inherits `base`.

![The first circle hole in VS Code. Hovering over the top of the cube highlights the j = 1 requirement, loop i.](screenshots/cube.png)

Click that face to **slice at `j = 1`**. AnTT recomputes its four edges. The long expression at `k = 0` reduces to `loop i`, matching `k = 1`. Both ends of `i` reduce to `base`.

<p align="center"><img width="470" alt="After slicing, the top and bottom edges of the square are loop i and the left and right edges are base." src="screenshots/slice.png"></p>

## List induction in the InfoView

We want to prove that `map` distributes over list append. In the `x ∷ xs` case, both sides start with `f x`. Once `ap` accounts for that shared head, the InfoView shows the same goal for the tail `xs`.

![The map_append induction step in VS Code. The InfoView shows the expected equality for xs, six local bindings, and split buttons for xs and ys.](screenshots/infoview.png)

Enter `map_append f xs ys` in the hole and choose **Refine** to finish the proof.

## Try it in VS Code

[Set up the extension](https://github.com/mmcqd/rattle/blob/27e5786e6d4ac2db1149348dc5baea6801ce8bad/antt/editors/vscode/README.md#try-it) from [PR #3](https://github.com/mmcqd/rattle/pull/3) and unpack [the example project](https://github.com/mmcqd/rattle/archive/refs/heads/media/antt-vscode.zip) inside `antt/`, next to `lib/`.

- In [Loops.antt](src/Loops.antt#L25-L31), replace the whole `hcom` after `λ j i.` with `{! diagonal i !}`. Choose **+ hcom**, then **1 → 0**. Fill both `i` sides with `point`, using **Refine** to commit each term. Open **Net**.
- In [Torus.antt](src/Torus.antt#L27-L39), replace the pair after `λ k.` on line 31 with `{!  !}`. Choose **Refine**, then click the top face of the cube.
- In [Lists.antt](src/Lists.antt#L4-L10), replace `(map_append f xs ys)` on line 10 with `{!  !}` to inspect the induction step.
