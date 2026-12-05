import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Config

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

private theorem usize_succ (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Std.Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  have hs := UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac)
  revert hs
  cases a + 1#usize <;> simp_all

private theorem index_ok (addresses : Slice Address) (at_ : Std.Usize)
    (h : at_.val < addresses.val.length) :
    Slice.index_usize addresses at_ = ok (addresses.val[at_.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem is_of_spec (a : Address) (e : Endpoint) :
    ∃ r, Address.is_of a e = ok r ∧ (r = true ↔ addrOf(a) = epOf(e).addr) := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
    { Endpoint.ZERO with addr := a.addr, wide := a.wide, port := 0#u16 } e
  exact ⟨r, by simp [Address.is_of, hr], hiff⟩

theorem own_loop_spec (e : Endpoint) (addresses : Slice Address) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ b, responder.udp.own_loop e addresses at_ = ok b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i ∧
          addrOf(addresses.val[i]'hi) = epOf(e).addr) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < Slice.len addresses) := by scalar_tac
    refine ⟨false, by unfold responder.udp.own_loop; simp [hge], ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, h1, _⟩; omega
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < Slice.len addresses := by scalar_tac
    have hltv : at_.val < addresses.val.length := by omega
    obtain ⟨b, hb, hbiff⟩ := is_of_spec (addresses.val[at_.val]'hltv) e
    cases b with
    | true =>
      refine ⟨true, ?_, fun _ => ⟨at_.val, hltv, le_refl _, hbiff.mp rfl⟩, fun _ => rfl⟩
      unfold responder.udp.own_loop
      simp [hlt, index_ok addresses at_ hltv, hb]
    | false =>
      have hmax : at_.val + 1 ≤ Usize.max := by
        have := addresses.property; scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ hmax
      obtain ⟨r, hr, hiff⟩ := ih at1 (by omega)
      refine ⟨r, ?_, ?_⟩
      · unfold responder.udp.own_loop
        simp [hlt, index_ok addresses at_ hltv, hb, hat1, hr]
      · rw [hiff]
        constructor
        · rintro ⟨i, hi, h1, heq⟩
          exact ⟨i, hi, by omega, heq⟩
        · rintro ⟨i, hi, h1, heq⟩
          by_cases hia : i = at_.val
          · subst hia; exact absurd (hbiff.mpr heq) (by decide)
          · exact ⟨i, hi, by omega, heq⟩

theorem same_family_loop_spec (addresses : Slice Address) (wide : Bool) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ o, responder.udp.same_family_loop addresses wide at_ = ok o ∧
        match o with
        | some a => a ∈ addresses.val ∧ a.wide = wide
        | none => ∀ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i →
            (addresses.val[i]'hi).wide ≠ wide := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < Slice.len addresses) := by scalar_tac
    refine ⟨none, by unfold responder.udp.same_family_loop; simp [hge], ?_⟩
    intro i hi h1; omega
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < Slice.len addresses := by scalar_tac
    have hltv : at_.val < addresses.val.length := by omega
    by_cases hw : (addresses.val[at_.val]'hltv).wide = wide
    · refine ⟨some (addresses.val[at_.val]'hltv), ?_, List.getElem_mem hltv, hw⟩
      unfold responder.udp.same_family_loop
      simp [hlt, index_ok addresses at_ hltv, hw]
    · have hmax : at_.val + 1 ≤ Usize.max := by
        have := addresses.property; scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ hmax
      obtain ⟨o, ho, hspec⟩ := ih at1 (by omega)
      refine ⟨o, ?_, ?_⟩
      · unfold responder.udp.same_family_loop
        simp [hlt, index_ok addresses at_ hltv, hw, hat1, ho]
      · cases o with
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
  obtain ⟨b, hb, hbiff⟩ := own_loop_spec local_ addresses addresses.val.length 0#usize (by simp)
  have hown : b = true ↔ epOf(local_).addr ∈ ownOf(addresses) := by
    rw [hbiff, List.mem_map]
    constructor
    · rintro ⟨i, hi, -, heq⟩
      exact ⟨addresses.val[i]'hi, List.getElem_mem hi, heq⟩
    · rintro ⟨a, ha, heq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨i, hi, Nat.zero_le _, heq⟩
  cases b with
  | true =>
    -- the reply `udp_reply` makes
    obtain ⟨res, hres⟩ : ∃ res, responder.udp.udp_reply local_ remote addresses = ok res := by
      simp [responder.udp.udp_reply, responder.udp.own, hb]
    have hres' := hres
    simp [responder.udp.udp_reply, responder.udp.own, hb] at hres'
    subst hres'
    refine ⟨_, hres, ?_, ?_⟩
    · intro rep hrep
      cases hrep
      have hm := hown.mp rfl
      exact ⟨rfl, hm, Or.inl rfl, rfl⟩
    · constructor
      · intro h; cases h
      · rintro ⟨hn, -⟩; exact absurd (hown.mp rfl) hn
  | false =>
    obtain ⟨o, ho, hspec⟩ := same_family_loop_spec addresses local_.wide
      addresses.val.length 0#usize (by simp)
    cases o with
    | none =>
      refine ⟨none, ?_, fun _ h => (by cases h), ⟨fun _ => ⟨?_, ?_⟩, fun _ => rfl⟩⟩
      · simp [responder.udp.udp_reply, responder.udp.own, responder.udp.same_family, hb, ho]
      · intro hm; exact absurd (hown.mpr hm) (by decide)
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact hspec i hi (Nat.zero_le _)
    | some a =>
      obtain ⟨ha, haw⟩ := hspec
      -- the reply `udp_reply` makes
      obtain ⟨res, hres⟩ : ∃ res, responder.udp.udp_reply local_ remote addresses = ok res := by
        simp [responder.udp.udp_reply, responder.udp.own, responder.udp.same_family, hb, ho]
      have hres' := hres
      simp [responder.udp.udp_reply, responder.udp.own, responder.udp.same_family, hb, ho] at hres'
      subst hres'
      refine ⟨_, hres, ?_, ?_⟩
      · intro rep hrep
        cases hrep
        have hmem : epOf(({ local_ with addr := a.addr, wide := a.wide } : Endpoint)).addr ∈
            ownOf(addresses) :=
          List.mem_map.mpr ⟨a, ha, rfl⟩
        refine ⟨rfl, hmem, Or.inr ⟨fun hm => ?_, hmem⟩, rfl⟩
        exact absurd (hown.mpr hm) (by decide)
      · constructor
        · intro h; cases h
        · rintro ⟨-, hno⟩; exact absurd haw (hno a ha)

end DnsResponderUdp
