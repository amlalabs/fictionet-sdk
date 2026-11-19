import TcpEngineRefines.View.Send

/-! # Moving the base of the retained text

`Ranges::release` moves the ranges' base from `base` to `base + k` and
drops the first `k` octets of the retained text (`ranges_release_spec`),
while `SentRing::acknowledge` keeps the base and text of its view
(`sent_acknowledge_spec`). `sentView_shift` joins them: when every entry's
text starts at or after `base + k`, the same ring is the same queue read
from `text.drop k` at `base + k`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- One entry read from `text.drop k` at `base + k`. -/
theorem sentRel_shift {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (k : Nat) (r : SentRel base text e s) (after : base + k ≤ (textStart e : Int)) :
    SentRel (base + k) (text.drop k) e s := by
  refine ⟨r.start, r.syn, r.fin, r.psh, r.len, ?_, after, r.firstSentAt, r.sentAt,
    r.transmissions, r.timeoutSent, r.probe, r.probeMtu⟩
  rw [r.data, List.drop_drop]
  congr 2
  omega

theorem forall2_shift {base : Int} {text : List UInt8} (k : Nat) :
    ∀ {l : List send.Sent} {out : List TcpSpec.Sent}, List.Forall₂ (SentRel base text) l out →
      (∀ e ∈ l, base + k ≤ (textStart e : Int)) →
      List.Forall₂ (SentRel (base + k) (text.drop k)) l out
  | _, _, .nil, _ => .nil
  | _, _, .cons r rest, after =>
    .cons (sentRel_shift k r (after _ (List.mem_cons_self ..)))
      (forall2_shift k rest fun e he => after e (List.mem_cons_of_mem _ he))

/-- The queue read from `text.drop k` at `base + k`, when every entry's
text starts at or after `base + k`. -/
theorem sentView_shift {SENT : Usize} {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)} (k : Nat)
    (v : SentView q base text out live)
    (after : ∀ e ∈ ringEntries q, base + k ≤ (textStart e : Int)) :
    SentView q (base + k) (text.drop k) out live := by
  refine ⟨v.head, v.len, ?_, v.texts, v.stamps, v.keyed⟩
  exact forall2_shift k v.entries after

#print axioms sentView_shift

end TcpEngineRefines
