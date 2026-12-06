import FictionetEngineDns
import DnsEngine.Record.Clause.Reply
import Dns.Facts.ProtoSpec
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.UsablePort
import DnsEngine.Effect.Lib.DnsNew
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Effect.Lib.ConfigUdpDelay
import DnsEngine.Effect.Lib.AddressIsOf
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Udp.Own
import DnsEngine.Effect.Responder.Udp.SameFamily
import DnsEngine.Effect.Responder.Udp.UdpReply

/-! # Where the responder sends a UDP reply, against `rfc/dns`

* `udp_reply_rfc`: `responder::udp::udp_reply` gives, for a query from `remote`
  to `local`, reply endpoints that meet `Dns.UdpReplyAddressing` (RFC 2181 4.1,
  4.2) with the server's own addresses as the addresses it may send from: to
  the query's source, from the port the query was sent to, from the address it
  was sent to when that is one of the server's, else from one of the server's
  addresses. It gives no reply only when the query's destination is not one of
  the server's addresses and the server holds no address of its family. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderUdp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

-- The spec's view of an endpoint and of an address: the address's four or
-- sixteen octets, and the port. Macros, so the accepted statement names only
-- the spec and the translation.
local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "addrOf(" a:term ")" : term =>
  `(((($a).addr.val.take (if ($a).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) :
    Dns.Bytes))

local macro "ownOf(" s:term ")" : term =>
  `((($s).val.map (fun a : Address => addrOf(a)) : List Dns.Bytes))

theorem is_of_spec (a : Address) (e : Endpoint) :
    ∃ r, Address.is_of a e = ok r ∧ (r = true ↔ addrOf(a) = epOf(e).addr) := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
    { Endpoint.ZERO with addr := a.addr, wide := a.wide, port := 0#u16 } e
  rw [DnsEffect.Lib.endpoint_same_addr_eq] at hr
  refine ⟨r, ?_, hiff⟩
  rw [DnsEffect.Lib.address_is_of_eq, ← DnsEffect.Lib.ok_inj hr]
  rfl

/-- The walk of `own` from `at_` (`DnsEffect.Responder.Udp.Own`): it answers
whether an address from `at_` on is `local`'s. -/
theorem own_walk (e : Endpoint) (addresses : Slice Address) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ b, DnsEffect.Responder.Udp.Own e addresses at_ b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i ∧
          addrOf(addresses.val[i]'hi) = epOf(e).addr) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    refine ⟨false, .none (by simp only [Slice.length]; omega), ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, h1, _⟩; omega
  | succ k ih =>
    intro at_ hk
    have hltv : at_.val < addresses.val.length := by omega
    have hread : addresses.val[at_.val]? = some (addresses.val[at_.val]'hltv) :=
      List.getElem?_eq_getElem hltv
    obtain ⟨b, hb, hbiff⟩ := is_of_spec (addresses.val[at_.val]'hltv) e
    cases b with
    | true =>
      exact ⟨true, .found hread hb, fun _ => ⟨at_.val, hltv, le_refl _, hbiff.mp rfl⟩,
        fun _ => rfl⟩
    | false =>
      obtain ⟨at1, -, hat1v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by have := addresses.property; scalar_tac))
      have hstep : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨r, hr, hiff⟩ := ih at1 (by omega)
      refine ⟨r, .next hread hb hstep hr, ?_⟩
      rw [hiff]
      constructor
      · rintro ⟨i, hi, h1, heq⟩
        exact ⟨i, hi, by omega, heq⟩
      · rintro ⟨i, hi, h1, heq⟩
        by_cases hia : i = at_.val
        · subst hia; exact absurd (hbiff.mpr heq) (by decide)
        · exact ⟨i, hi, by omega, heq⟩

/-- The walk of `same_family` from `at_` (`DnsEffect.Responder.Udp.SameFamily`):
it answers an address of the family from `at_` on, or none when there is none. -/
theorem same_family_walk (addresses : Slice Address) (wide : Bool) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ o, DnsEffect.Responder.Udp.SameFamily addresses wide at_ o ∧
        match o with
        | some a => a ∈ addresses.val ∧ a.wide = wide
        | none => ∀ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i →
            (addresses.val[i]'hi).wide ≠ wide := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    refine ⟨none, .none (by simp only [Slice.length]; omega), ?_⟩
    intro i hi h1; omega
  | succ k ih =>
    intro at_ hk
    have hltv : at_.val < addresses.val.length := by omega
    have hread : addresses.val[at_.val]? = some (addresses.val[at_.val]'hltv) :=
      List.getElem?_eq_getElem hltv
    by_cases hw : (addresses.val[at_.val]'hltv).wide = wide
    · exact ⟨some (addresses.val[at_.val]'hltv), .found hread hw, List.getElem_mem hltv, hw⟩
    · obtain ⟨at1, -, hat1v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by have := addresses.property; scalar_tac))
      have hstep : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨o, ho, hspec⟩ := ih at1 (by omega)
      refine ⟨o, .next hread hw hstep ho, ?_⟩
      cases o with
      | some a => exact hspec
      | none =>
        intro i hi h1
        by_cases hia : i = at_.val
        · subst hia; exact hw
        · exact hspec i hi (by omega)

/-- RFC 2181 4.1 and 4.2: the reply to a UDP query from `remote` to `local`
goes to `remote`, from `local`'s port, and from `local`'s address when the
server holds it, else from an address the server holds (of `local`'s family).
With the server's addresses as the addresses it may send from, the endpoints
meet `Dns.UdpReplyAddressing`. There is no reply only when the server holds
neither `local`'s address nor any address of its family. -/
theorem udp_reply_rfc (local_ remote : Endpoint) (addresses : Slice Address) :
    ∃ res, responder.udp.udp_reply local_ remote addresses = ok res ∧
      (∀ rep, res = some rep →
        Dns.UdpReplyAddressing (fun a => a ∈ ownOf(addresses)) ownOf(addresses)
          epOf(remote) epOf(local_) epOf(rep.local) epOf(rep.remote)) ∧
      (res = none ↔ epOf(local_).addr ∉ ownOf(addresses) ∧
        ∀ a ∈ addresses.val, a.wide ≠ local_.wide) := by
  obtain ⟨b, hwalk, hbiff⟩ := own_walk local_ addresses addresses.val.length 0#usize (by simp)
  have hb := (DnsEffect.Responder.Udp.own_effect local_ addresses b).mpr hwalk
  have hown : b = true ↔ epOf(local_).addr ∈ ownOf(addresses) := by
    rw [hbiff, List.mem_map]
    constructor
    · rintro ⟨i, hi, -, heq⟩
      exact ⟨addresses.val[i]'hi, List.getElem_mem hi, heq⟩
    · rintro ⟨a, ha, heq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨i, hi, Nat.zero_le _, heq⟩
  obtain ⟨o, hfwalk, hspec⟩ := same_family_walk addresses local_.wide
    addresses.val.length 0#usize (by simp)
  have ho := (DnsEffect.Responder.Udp.same_family_effect local_ addresses o).mpr hfwalk
  obtain ⟨res, hres⟩ := DnsEffect.Responder.Udp.udp_reply_answers local_ remote addresses hb ho
  refine ⟨res, hres, ?_⟩
  cases (DnsEffect.Responder.Udp.udp_reply_effect local_ remote addresses res).mp hres with
  | own owned loc rem =>
    have hbt : b = true := DnsEffect.Lib.ok_inj (hb.symm.trans owned)
    have hm := hown.mp hbt
    refine ⟨?_, ?_⟩
    · intro rep hrep
      cases hrep
      rw [loc, rem]
      exact DnsReplyFields.udpReplyAddressing_iff.mpr
        { dst := rfl, permitted_src := hm, src := Or.inl rfl, port := rfl }
    · constructor
      · intro h; cases h
      · rintro ⟨hn, -⟩; exact absurd hm hn
  | @family adr r notOwned found loc rem =>
    have hbf : b = false := DnsEffect.Lib.ok_inj (hb.symm.trans notOwned)
    have hof : o = some adr := DnsEffect.Lib.ok_inj (ho.symm.trans found)
    subst hof
    obtain ⟨ha, haw⟩ := hspec
    have hnm : epOf(local_).addr ∉ ownOf(addresses) := by
      intro hm; rw [hown.mpr hm] at hbf; cases hbf
    refine ⟨?_, ?_⟩
    · intro rep hrep
      cases hrep
      rw [loc, rem]
      have hmem : epOf(({ local_ with addr := adr.addr, wide := adr.wide } : Endpoint)).addr ∈
          ownOf(addresses) :=
        List.mem_map.mpr ⟨adr, ha, rfl⟩
      exact DnsReplyFields.udpReplyAddressing_iff.mpr
        { dst := rfl, permitted_src := hmem, src := Or.inr ⟨hnm, hmem⟩, port := rfl }
    · constructor
      · intro h; cases h
      · rintro ⟨-, hno⟩; exact absurd haw (hno adr ha)
  | none notOwned found =>
    have hbf : b = false := DnsEffect.Lib.ok_inj (hb.symm.trans notOwned)
    have hof : o = none := DnsEffect.Lib.ok_inj (ho.symm.trans found)
    subst hof
    refine ⟨fun _ h => (by cases h), fun _ => ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro hm; rw [hown.mpr hm] at hbf; cases hbf
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact hspec i hi (Nat.zero_le _)

end DnsResponderUdp
