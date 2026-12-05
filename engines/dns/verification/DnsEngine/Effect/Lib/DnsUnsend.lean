import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::unsend`, the one place proofs read it

`unsend` finds the live lookup with handle `handle`; when it is there and
its slot is in range, it takes back from the lookup the TCP send to the
server at `remote` (`reply::server_at`, then `lookup::unsend`) and writes
the row back; otherwise it changes nothing. `dns_unsend_effect` states a
run as `DnsUnsendRun`; it is the only proof that unfolds `Dns.unsend`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `unsend` on handle `handle` did. -/
inductive DnsUnsendRun (s : Dns L S A C Q P X) (handle : U64) (remote : Endpoint) :
    Dns L S A C Q P X → Prop
  /-- No live lookup holds the handle. -/
  | missing {idx : Usize}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (gone : ¬ idx < s.lookups.count) :
      DnsUnsendRun s handle remote s
  /-- The lookup's slot is out of range. -/
  | outside {idx slot : Usize}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (live : idx < s.lookups.count)
      (locate : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups idx = ok slot)
      (out : ¬ slot < L) :
      DnsUnsendRun s handle remote s
  /-- The send to the server at `remote` is taken back. -/
  | unsent {idx slot server : Usize} {row row' : Pending S A}
      (find : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups handle = ok idx)
      (live : idx < s.lookups.count)
      (locate : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups idx = ok slot)
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (serve : reply.server_at row remote = ok server)
      (unsend : lookup.unsend row server = ok row') :
      DnsUnsendRun s handle remote (withRow s slot row')

private theorem dns_unsend_of_run {s s' : Dns L S A C Q P X} {handle : U64} {remote : Endpoint}
    (run : DnsUnsendRun s handle remote s') : Dns.unsend s handle remote = ok s' := by
  cases run with
  | missing find gone =>
    unfold Dns.unsend
    simp only [find, bind_ok, bind_tc_ok, gone, ↓reduceIte]
  | outside find live locate out =>
    unfold Dns.unsend
    simp only [find, bind_ok, bind_tc_ok, live, ↓reduceIte, locate, out]
  | unsent find live locate inside read serve unsend =>
    unfold Dns.unsend
    simp only [find, bind_ok, bind_tc_ok, live, ↓reduceIte, locate, inside, read, serve]
    rw [rows_index_mut s _ _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, unsend]
    rfl

private theorem dns_unsend_run_of {s s' : Dns L S A C Q P X} {handle : U64} {remote : Endpoint}
    (h : Dns.unsend s handle remote = ok s') : DnsUnsendRun s handle remote s' := by
  unfold Dns.unsend at h
  obtain ⟨idx, find, h⟩ := bind_ok_inv h
  by_cases live : idx < s.lookups.count
  · simp only [live, ↓reduceIte] at h
    obtain ⟨slot, locate, h⟩ := bind_ok_inv h
    by_cases inside : slot < L
    · simp only [inside, ↓reduceIte] at h
      obtain ⟨row, read, h⟩ := bind_ok_inv h
      obtain ⟨server, serve, h⟩ := bind_ok_inv h
      rw [rows_index_mut s _ _ read] at h
      simp only [bind_ok, bind_tc_ok, uncurry_apply_pair] at h
      obtain ⟨row', unsend, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      exact .unsent find live locate inside read serve unsend
    · simp only [inside, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside find live locate inside
  · simp only [live, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .missing find live

/-- The effect lemma of `Dns::unsend`. -/
theorem dns_unsend_effect (s s' : Dns L S A C Q P X) (handle : U64) (remote : Endpoint) :
    Dns.unsend s handle remote = ok s' ↔ DnsUnsendRun s handle remote s' :=
  ⟨dns_unsend_run_of, dns_unsend_of_run⟩

/-- `unsend` changes the lookups only. -/
theorem DnsUnsendRun.same {s s' : Dns L S A C Q P X} {handle : U64} {remote : Endpoint}
    (run : DnsUnsendRun s handle remote s') :
    ∀ p, p ∉ [DnsPart.lookups] → p.Same s s' := by
  cases run with
  | missing => intro p _; exact DnsPart.Same.refl p s
  | outside => intro p _; exact DnsPart.Same.refl p s
  | unsent => exact withRow_same s _ _

end DnsEffect.Lib
