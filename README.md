# Maximizing packed cells in a rectangle at fixed occupancy

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

Read the [article](paper/crosses.pdf) or its [LaTeX source](paper/crosses.tex). Given positive binary dimensions n and r and occupancy m between 0 and nr, the algorithm returns the greatest number of occupied interior cells whose four orthogonal neighbours are occupied. It computes a value without expanding the board. On a 3 by 3 board, five occupied cells suffice for one packed cell.

## Reproduction

Run the following commands at the repository root with Python 3.10 or later. The solver consumes three binary integers and returns one binary integer. The second command checks small boards by direct enumeration.

    printf '11 11 101\n' | python3 -B code/solve.py
    python3 -B code/check.py

With Lean 4.33.1 and the dependencies in the committed Lake manifest, start from a fresh checkout. Fetch the pinned dependencies and their compiled cache by the standard Mathlib procedure. The verifier requires the project's own build directory to be absent.

    cd lean
    lake exe cache get
    LEAN_NUM_THREADS=1 lake env python3 -IB verify.py

Each project module is compiled from source and replayed separately. The verifier checks the dependency commits, prints definitions and public theorem types and rejects unexpected axioms. It uses the standard Lean kernel and permits only propext, Classical.choice and Quot.sound. No external computational certificate enters the proof. To build the article, run pdflatex twice in paper with crosses.tex as input.

## What the proof establishes

* In Board the outer rectangle is zero-based. Its inner coordinates range from 1 to n−2 and 1 to r−2. The centre and its four neighbours are all required. The union extends to the outer rows and columns.
* Upper bounds the boundary after replacing each arm by its suffix maxima and removing empty rows. Lower realizes the drops by nested segments. Budget proves the optimal numerical profile, including the even-square exception and the search invariant.
* Filling proves deletion and exact filling. Result proves Cross282.board_maximum. The conclusion includes both a placement attaining the score and a universal upper bound over all placements of the same occupancy.
* Contracts proves Cross282.capacity_exact for both positive inner dimensions and all nonnegative budgets. Cross282.main_result joins the board optimum to the arithmetic trace in Cost. Cross282.Cost.run_loop relates that trace to the ordinary loop on boards with both dimensions at least three.
* Bit costs refer to the arithmetic model defined in Cost. The Python implementation is a reference program tested separately. The formal proof makes no assertion about interpreter performance.

The article distinguishes the fixed-occupancy extremum from the counting problem and the unbounded lattice problem. It makes no priority claim.

## Attribution and rights

Bowen Zuo provided the ideas, decisions and methods. AI assisted with code, formal proofs and writing. Xiaojuan Luo oversaw the research direction. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

Original code and verification scripts are under [Apache-2.0](LICENSE). The article and its LaTeX source are copyright 2026 Bowen Zuo and Xiaojuan Luo, with separate rights reserved. Third-party dependencies retain their own licences.
