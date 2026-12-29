# /// script
# requires-python = ">=3.10,<3.15"
# dependencies = ["matplotlib==3.10.8"]
# ///
"""Plot the two Gallager branches for the binary example in Roth 4.7.

Run: uv run --python 3.13 tools/viz/plot_roth_binary_gallager.py
"""

from math import log2, sqrt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

p = 0.1


def entropy(x):
    return -x * log2(x) - (1 - x) * log2(1 - x)


def divergence(x):
    return x * log2(x / p) + (1 - x) * log2((1 - x) / (1 - p))


def main():
    crossover = 1 / (1 + sqrt((1 - p) / p))
    critical = 1 - entropy(crossover)
    capacity = 1 - entropy(p)
    intercept = 1 - 2 * log2(sqrt(1 - p) + sqrt(p))
    crossovers = [crossover + (p - crossover) * i / 200 for i in range(201)]

    plt.rcParams.update({"svg.fonttype": "none", "svg.hashsalt": "roth-example-4-7"})
    fig, ax = plt.subplots(figsize=(6.8, 4.2), layout="constrained")
    ax.plot([0, critical], [intercept, intercept - critical], color="#985026", lw=2.5,
            label="Linear branch")
    ax.plot([1 - entropy(x) for x in crossovers], [divergence(x) for x in crossovers],
            color="#176276", lw=2.5, label="Relative-entropy branch")
    ax.scatter([0, critical, capacity], [intercept, intercept - critical, 0],
               color="#213345", s=22, zorder=3, clip_on=False)
    ax.annotate(f"E(0) = {intercept:.4f}", (0, intercept),
                xytext=(24, 0), textcoords="offset points", fontsize=10,
                arrowprops={"arrowstyle": "-", "color": "#536270"})
    ax.annotate(f"Critical rate {critical:.4f}", (critical, intercept - critical),
                xytext=(12, 20), textcoords="offset points", fontsize=10,
                arrowprops={"arrowstyle": "-", "color": "#536270"})
    ax.annotate(f"Capacity {capacity:.4f}", (capacity, 0),
                xytext=(-14, 18), textcoords="offset points", ha="right", fontsize=10,
                arrowprops={"arrowstyle": "-", "color": "#536270"})
    ax.set(xlim=(0, 0.57), ylim=(0, 0.35), xlabel="Code rate R (bits per channel use)",
           ylabel="Random-coding exponent (bits per channel use)",
           title="Binary symmetric channel with 10% crossover")
    ax.grid(alpha=0.22)
    ax.set_axisbelow(True)
    ax.legend(frameon=False)
    out = Path(__file__).resolve().parents[2] / "results" / "roth-2006-example-4-7.svg"
    fig.savefig(out, format="svg", metadata={"Date": None})
    svg = out.read_text(encoding="utf-8")
    out.write_text("\n".join(line.rstrip() for line in svg.splitlines()) + "\n", encoding="utf-8")
    plt.close(fig)


if __name__ == "__main__":
    main()
