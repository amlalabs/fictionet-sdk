import DhcpClientCollect
import DhcpClientParameter

/-! # Whether an offer is acceptable

`acceptable_spec`: the translated `acceptable` is `acceptableOffer`
(RFC 2131 sections 4.2 and 4.4.1): a listed server when the
configuration lists servers (`server_acceptable_spec`), an offered lease
no shorter than the minimum (`lease_acceptable_spec`), and every required
parameter among the message's configuration parameters
(`acceptable_loop_spec` through `client_parameter_spec`). Only the scratch
buffer changes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

theorem dur_le_spec (a b : Duration) : dur_le a b = ok (Dhcp.durLe (dur a) (dur b)) := by
  cases a <;> cases b <;> simp [dur_le, dur, Dhcp.durLe, UScalar.le_equiv]

/-- A loop over the rows of `l` from `i` that returns `true` at the first
row where `p` holds and `false` past the end is `any p` of those rows.
Every early-exit search loop of the engine has this shape. -/
theorem scan_spec {α : Type} (l : Slice α) (P : α → Result Bool) (p : α → Bool)
    (hP : ∀ y, P y = ok (p y)) (f : Usize → Result Bool)
    (hf : ∀ i, f i = if i < Slice.len l then (do
        let y ← Slice.index_usize l i
        let b ← P y
        if b then ok true else do
          let i2 ← i + 1#usize
          f i2) else ok false) :
    ∀ i : Usize, i.val ≤ l.val.length → f i = ok ((l.val.drop i.val).any p) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  suffices H : ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      f i = ok ((l.val.drop i.val).any p) from fun i hi => H _ i (Nat.le_refl _) hi
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [hf]; simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [hf]
      simp only [hlt, ↓reduceIte, hy, bind_ok, hP]
      rw [hdrop, List.any_cons]
      cases hp : p y
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok, Bool.false_or]
        rw [ih i2 (by omega) (by omega), hi2']
      · simp
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [hf]; simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- The loop of `contains` from row `i`: it stops at the first match. -/
theorem contains_loop_spec (l : Slice U32) (x : U32) :
    ∀ (k : Nat) (i : Usize), l.val.length - i.val ≤ k → i.val ≤ l.val.length →
      contains_loop l x i = ok (((l.val.drop i.val).map w32).contains (w32 x)) := by
  have hlen : (Slice.len l).val = l.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
    rw [contains_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ k ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [contains_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok]
      rw [hdrop, List.map_cons, List.contains_cons]
      by_cases e : y = x
      · subst e; simp
      · have hne : (w32 x == w32 y) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun h => e ((w32_eq_iff _ _).mp h).symm
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        simp only [e, ↓reduceIte, hi2, bind_ok, hne, Bool.false_or]
        rw [ih i2 (by omega) (by omega), hi2']
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, hlen]; omega
      rw [contains_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

theorem contains_spec (l : Slice U32) (x : U32) :
    contains l x = ok ((l.val.map w32).contains (w32 x)) := by
  unfold contains
  rw [contains_loop_spec l x l.val.length 0#usize (by simp) (by simp)]
  simp

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- `server_acceptable`: the server part of `acceptableOffer`. -/
theorem server_acceptable_spec {c : DhcpEngineSpec.ClientConfig} (s : Client B OFFERS OUT)
    (hc : Corresponds OFFERS OUT s.config c) (server : U32) :
    Client.server_acceptable inst cl s server =
      ok (match c.acceptableServers with
        | none => true
        | some servers => servers.contains (w32 server)) := by
  unfold Client.server_acceptable
  rw [hc.acceptableServers]
  cases h : s.config.acceptable_servers with
  | none => rfl
  | some l =>
    simp [contains_spec, alloc.vec.Vec.deref]

/-- `lease_acceptable`: the lease part of `acceptableOffer`. -/
theorem lease_acceptable_spec {c : DhcpEngineSpec.ClientConfig} (s : Client B OFFERS OUT)
    (hc : Corresponds OFFERS OUT s.config c) (lease : Option Duration) :
    Client.lease_acceptable inst cl s lease =
      ok ((lease.map dur).any (fun d => Dhcp.durLe c.minimumOfferLease d)) := by
  unfold Client.lease_acceptable
  rw [hc.minimumOfferLease]
  cases lease with
  | none => rfl
  | some d =>
    show dur_le _ d = _
    rw [dur_le_spec]
    rfl

/-- `parameter` on the client: `parameter_in` with the client's index and
scratch buffer, which keeps its length. -/
theorem client_parameter_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT)
    (hsc : s.scratch.val.length = 65507) (m : Received B) (code : U8) (hr : Reads s bytes m) :
    ∃ sc, Client.parameter inst cl s m code =
        ok ((DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
          (fun p => p.code == w8 code), { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length := by
  obtain ⟨sc', hp, hlen⟩ := parameter_in_spec hb s.index s.scratch.slice m code hr.long
    hr.room (le_of_eq hsc) hr.index
  refine ⟨{ slice := sc' }, ?_, hlen⟩
  unfold Client.parameter
  simp [lift, alloc.vec.Vec.deref_mut, hp]

/-- The loop of `acceptable` from row `i`: every remaining required code
is a configuration parameter of the message. -/
theorem acceptable_loop_spec (hb : AsBytes inst bytes) (m : Received B) (count : Usize) :
    ∀ (k : Nat) (s : Client B OFFERS OUT) (all : Bool) (i : Usize),
      count.val = s.config.required_offer_parameters.val.length →
      count.val - i.val ≤ k → i.val ≤ count.val →
      s.scratch.val.length = 65507 → Reads s bytes m →
      ∃ sc, Client.acceptable_loop inst cl s m count all i =
          ok (all && (s.config.required_offer_parameters.val.drop i.val).all
            (fun code => (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
              (fun p => p.code == w8 code)), { s with scratch := sc }) ∧
        sc.val.length = s.scratch.val.length := by
  intro k
  induction k with
  | zero =>
    intro s all i hcount hk hle hsc hr
    have hge : ¬ i < count := by rw [UScalar.lt_equiv]; omega
    refine ⟨s.scratch, ?_, rfl⟩
    rw [Client.acceptable_loop]
    simp only [hge, ↓reduceIte]
    have : s.config.required_offer_parameters.val.drop i.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ k ih =>
    intro s all i hcount hk hle hsc hr
    by_cases hi : i.val < count.val
    · have hlt : i < count := by rw [UScalar.lt_equiv]; exact hi
      have hi' : i.val < s.config.required_offer_parameters.val.length := by omega
      obtain ⟨code, hcode, hcodev⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec
        s.config.required_offer_parameters i hi')
      obtain ⟨sc1, hp, hl1⟩ := client_parameter_spec (cl := cl) hb s hsc m code hr
      have hdrop : s.config.required_offer_parameters.val.drop i.val =
          code :: s.config.required_offer_parameters.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi', ← hcodev]
      have hr1 : Reads { s with scratch := sc1 } bytes m := hr.scratch sc1 hl1
      have hsc1 : sc1.val.length = 65507 := by rw [hl1, hsc]
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have e : Client.acceptable_loop inst cl s m count all i =
          (if (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
              (fun p => p.code == w8 code) = true
            then Client.acceptable_loop inst cl { s with scratch := sc1 } m count all i2
            else Client.acceptable_loop inst cl { s with scratch := sc1 } m count false count) := by
        rw [Client.acceptable_loop]
        simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, hcode, bind_ok]
        rw [hp, bind_ok]
        cases (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
            (fun p => p.code == w8 code) <;> simp [hi2]
      rw [e, hdrop, List.all_cons]
      cases hb1 : (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
          (fun p => p.code == w8 code) with
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        obtain ⟨sc2, h2, hl2⟩ := ih { s with scratch := sc1 } all i2 hcount (by omega)
          (by omega) hsc1 hr1
        refine ⟨sc2, ?_, by rw [hl2, hl1]⟩
        rw [h2, hi2']
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        obtain ⟨sc2, h2, hl2⟩ := ih { s with scratch := sc1 } false count hcount (by omega)
          (le_refl _) hsc1 hr1
        refine ⟨sc2, ?_, by rw [hl2, hl1]⟩
        rw [h2]
        simp
    · have hge : ¬ i < count := by rw [UScalar.lt_equiv]; omega
      refine ⟨s.scratch, ?_, rfl⟩
      rw [Client.acceptable_loop]
      simp only [hge, ↓reduceIte]
      have : s.config.required_offer_parameters.val.drop i.val = [] :=
        List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `acceptable` is `acceptableOffer` for a decoded message whose server
is `server` (option 54) and whose offered lease is `lease` (option 51). -/
theorem acceptable_spec {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (s : Client B OFFERS OUT) (hf : Fixed c s) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m) (server : U32)
    (hs : (msgOf bytes m).serverId = some (w32 server)) (lease : Option Duration)
    (hl : lease.map dur = (msgOf bytes m).leaseTime) :
    ∃ sc, Client.acceptable inst cl s m server lease =
        ok (DhcpEngineSpec.acceptableOffer c (msgOf bytes m), { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length := by
  have hc := hf.config
  have hreq : c.requiredOfferParameters.all
      (fun code => (msgOf bytes m).parameters.any (fun p => p.code == code)) =
      s.config.required_offer_parameters.val.all
        (fun code => (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
          (fun p => p.code == w8 code)) := by
    rw [hc.requiredOfferParameters, msgOf_parameters hd, List.all_map]
    rfl
  have tail : ∃ sc,
      (if (lease.map dur).any (fun d => Dhcp.durLe c.minimumOfferLease d) = true then
        Client.acceptable_loop inst cl s m (alloc.vec.Vec.len s.config.required_offer_parameters)
          true 0#usize
      else ok (false, s)) =
        ok ((lease.map dur).any (fun d => Dhcp.durLe c.minimumOfferLease d) &&
          s.config.required_offer_parameters.val.all
            (fun code => (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
              (fun p => p.code == w8 code)), { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length := by
    cases (lease.map dur).any (fun d => Dhcp.durLe c.minimumOfferLease d) with
    | false => exact ⟨s.scratch, by simp, rfl⟩
    | true =>
      obtain ⟨sc, h, hlen⟩ := acceptable_loop_spec (cl := cl) hb m
        (alloc.vec.Vec.len s.config.required_offer_parameters)
        s.config.required_offer_parameters.val.length s true 0#usize (by simp) (by simp)
        (by simp) hf.scratch hr
      exact ⟨sc, by simp [h], hlen⟩
  unfold DhcpEngineSpec.acceptableOffer
  rw [hreq, hs, ← hl]
  unfold Client.acceptable
  rw [server_acceptable_spec s hc server, bind_ok]
  cases hcs : c.acceptableServers with
  | none =>
    simp only [↓reduceIte, lease_acceptable_spec s hc lease, bind_ok, Bool.true_and]
    exact tail
  | some servers =>
    simp only [Option.any_some]
    cases servers.contains (w32 server) with
    | false => exact ⟨s.scratch, by simp, rfl⟩
    | true =>
      simp only [↓reduceIte, lease_acceptable_spec s hc lease, bind_ok, Bool.true_and]
      exact tail

end Client

end DhcpClient

#print axioms DhcpClient.contains_spec
#print axioms DhcpClient.acceptable_spec
