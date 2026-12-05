import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.DnsReduceRow

/-! # `Dns::reduce_udp`, the one place proofs read it

`reduce_udp` finds the live lookup with handle `handle`; when it is there,
its slot is in range and `lookup::reduce_allowed` allows the new UDP payload
size, it lowers the size and spends one unit of work (`reduce_row`);
otherwise it changes nothing. `dns_reduce_udp_effect` states a run as
`DnsReduceUdpRun`; it is the only proof that unfolds `Dns.reduce_udp`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `reduce_udp` on handle `handle` did. -/
inductive DnsReduceUdpRun (s : Dns L S A C Q P X) (handle : U64) (size : U16) :
    Dns L S A C Q P X → Prop
  /-- No live lookup holds the handle. -/
  | missing {idx : Usize}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (gone : ¬ idx < s.lookups.count) :
      DnsReduceUdpRun s handle size s
  /-- The lookup's slot is out of range. -/
  | outside {idx slot : Usize}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (live : idx < s.lookups.count)
      (locate : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups idx = ok slot)
      (out : ¬ slot < L) :
      DnsReduceUdpRun s handle size s
  /-- `reduce_allowed` refuses the size. -/
  | refused {idx slot : Usize} {row : Pending S A}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (live : idx < s.lookups.count)
      (locate : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups idx = ok slot)
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (deny : lookup.reduce_allowed row s.now size s.config.udp_receive = ok false) :
      DnsReduceUdpRun s handle size s
  /-- The size is lowered (`reduce_row`). -/
  | reduced {idx slot : Usize} {row : Pending S A} {s' : Dns L S A C Q P X}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (live : idx < s.lookups.count)
      (locate : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups idx = ok slot)
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (allow : lookup.reduce_allowed row s.now size s.config.udp_receive = ok true)
      (reduce : Dns.reduce_row s slot size = ok s') :
      DnsReduceUdpRun s handle size s'

private theorem dns_reduce_udp_of_run {s s' : Dns L S A C Q P X} {handle : U64} {size : U16}
    (run : DnsReduceUdpRun s handle size s') : Dns.reduce_udp s handle size = ok s' := by
  cases run with
  | missing find gone =>
    unfold Dns.reduce_udp
    simp only [find, bind_ok, bind_tc_ok, gone, ↓reduceIte]
  | outside find live locate out =>
    unfold Dns.reduce_udp
    simp only [find, bind_ok, bind_tc_ok, live, ↓reduceIte, locate, out]
  | refused find live locate inside read deny =>
    unfold Dns.reduce_udp
    simp only [find, bind_ok, bind_tc_ok, live, ↓reduceIte, locate, inside, read, deny,
      Bool.false_eq_true]
  | reduced find live locate inside read allow reduce =>
    unfold Dns.reduce_udp
    simp only [find, bind_ok, bind_tc_ok, live, ↓reduceIte, locate, inside, read, allow, reduce]

private theorem dns_reduce_udp_run_of {s s' : Dns L S A C Q P X} {handle : U64} {size : U16}
    (h : Dns.reduce_udp s handle size = ok s') : DnsReduceUdpRun s handle size s' := by
  unfold Dns.reduce_udp at h
  obtain ⟨idx, find, h⟩ := bind_ok_inv h
  by_cases live : idx < s.lookups.count
  · simp only [live, ↓reduceIte] at h
    obtain ⟨slot, locate, h⟩ := bind_ok_inv h
    by_cases inside : slot < L
    · simp only [inside, ↓reduceIte] at h
      obtain ⟨row, read, h⟩ := bind_ok_inv h
      obtain ⟨b, allow, h⟩ := bind_ok_inv h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .refused find live locate inside read allow
      | true =>
        simp only [↓reduceIte] at h
        exact .reduced find live locate inside read allow h
    · simp only [inside, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside find live locate inside
  · simp only [live, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .missing find live

/-- The effect lemma of `Dns::reduce_udp`. -/
theorem dns_reduce_udp_effect (s s' : Dns L S A C Q P X) (handle : U64) (size : U16) :
    Dns.reduce_udp s handle size = ok s' ↔ DnsReduceUdpRun s handle size s' :=
  ⟨dns_reduce_udp_run_of, dns_reduce_udp_of_run⟩

/-- `reduce_udp` changes the lookups and the credits only. -/
theorem DnsReduceUdpRun.same {s s' : Dns L S A C Q P X} {handle : U64} {size : U16}
    (run : DnsReduceUdpRun s handle size s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits] → p.Same s s' := by
  cases run with
  | missing => intro p _; exact DnsPart.Same.refl p s
  | outside => intro p _; exact DnsPart.Same.refl p s
  | refused => intro p _; exact DnsPart.Same.refl p s
  | reduced find live locate inside read allow reduce =>
    exact ((dns_reduce_row_effect _ _ _ _).mp reduce).same

end DnsEffect.Lib
