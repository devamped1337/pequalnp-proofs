"""Independently replay the reconstructed projective-plane boundary, without Lean."""
import json
from pathlib import Path

N = 13
ALL = (1 << N) - 1
incident = [(p, l) for p in range(N) for l in range(N) if (p - l) % N in {0, 1, 3, 9}]
point_n = [sum(1 << l for a, l in incident if a == p) for p in range(N)]
line_n = [sum(1 << p for p, b in incident if b == l) for l in range(N)]

def union_neighbors(mask, neighbors):
    result = 0
    for i in range(N):
        if mask >> i & 1:
            result |= neighbors[i]
    return result

def maximal_independent_pairs():
    pairs = set()
    for x in range(1 << N):
        y = ALL ^ union_neighbors(x, point_n)
        closed_x = ALL ^ union_neighbors(y, line_n)
        pairs.add((closed_x,y))
    return sorted(pairs)

def is_degenerate(x, y):
    return any(x & ~m == 0 for m in line_n) or any(y & ~m == 0 for m in point_n)

def evaluate(gates, output, x, y):
    values = [bool(x >> i & 1) for i in range(N)] + [bool(y >> i & 1) for i in range(N)] + [True, False]
    for op, a, b in gates:
        assert 0 <= a < len(values) and 0 <= b < len(values) and op in (0,1)
        values.append((values[a] and values[b]) if op == 0 else (values[a] or values[b]))
    assert 0 <= output < len(values)
    return values[output]

def baseline():
    gates = []
    def gate(op, a, b):
        gates.append([op,a,b])
        return 27 + len(gates)
    stars = []
    for p in range(N):
        y = [N + l for a,l in incident if a == p]
        q = y[0]
        for r in y[1:]:
            q = gate(1,q,r)
        stars.append(gate(0,p,q))
    out = stars[0]
    for g in stars[1:]:
        out = gate(1,out,g)
    return gates,out

def check(gates, out, neg):
    return {
        "gate_count":len(gates),
        "missed_positive_pairs":[[p,l] for p,l in incident if not evaluate(gates,out,1<<p,1<<l)],
        "accepted_negative_count":sum(evaluate(gates,out,x,y) for x,y in neg),
        "negative_count":len(neg)
    }

if __name__ == "__main__":
    independent = maximal_independent_pairs()
    weak = [(x,y) for x,y in independent if is_degenerate(x,y)]
    assert len(incident)==52 and len(independent)==704 and len(weak)==236
    gates,out = baseline()
    b = check(gates,out,independent)
    candidate=json.loads(Path(__file__).with_name("candidate-61.json").read_text(encoding="utf-8"))
    c = check(candidate["gates"],candidate["output"],weak)
    assert b["gate_count"]==64 and not b["missed_positive_pairs"] and b["accepted_negative_count"]==0
    assert c["gate_count"]==61 and c["missed_positive_pairs"]==[[4,1],[9,8],[9,9]] and c["accepted_negative_count"]==0
    print(json.dumps({"reconstructed_boundary":{"positives":len(incident),"required_negatives":len(weak),"all_maximal_independent_negatives":len(independent)},"baseline":b,"near_miss":c,"warning":"The 61-gate network is not a valid witness. This replay does not verify the upstream Lean declaration or prove a lower bound."},indent=2))
