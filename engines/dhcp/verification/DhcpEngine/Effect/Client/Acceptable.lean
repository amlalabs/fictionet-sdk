import FictionetEngineDhcp.Groups.Client_acceptable_loop
import DhcpEngine.Effect.Result

/-! # `Client::acceptable` and its loop, the one place proofs read them

Form: Run + iff (`AcceptableLoopRun`, `AcceptableRun`, `acceptable_loop_effect`, `acceptable_effect`).

An offer is acceptable when its server is (`Client.server_acceptable`), its
lease is (`Client.lease_acceptable`), and it carries every parameter the
client requires (`AcceptableLoopRun`: `Client.parameter` for each code of
`required_offer_parameters`, stopping at the first one missing).
`acceptable_effect` and `acceptable_loop_effect` state the runs. These are
the only proofs that unfold `Client.acceptable` and `Client.acceptable_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of the loop over the required parameters, from index `i`. -/
inductive AcceptableLoopRun (m : Received B) (required : server.config.Span) (count : Usize) :
    Client B M V D W S OFFERS OUT → Bool → Usize → Bool × Client B M V D W S OFFERS OUT → Prop
  | done {c : Client B M V D W S OFFERS OUT} {all : Bool} {i : Usize} (stop : ¬ i < count) :
      AcceptableLoopRun m required count c all i (all, c)
  | held {c c₁ : Client B M V D W S OFFERS OUT} {all : Bool} {i i₁ : Usize} {s s₁ : Slice U8}
      {code : U8} {r : Bool × Client B M V D W S OFFERS OUT}
      (more : i < count)
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok s)
      (span : span_octets s required = ok s₁) (entry : Slice.index_usize s₁ i = ok code)
      (param : Client.parameter asRef cl inst c m code = ok (true, c₁))
      (next : i + 1#usize = ok i₁) (rest : AcceptableLoopRun m required count c₁ all i₁ r) :
      AcceptableLoopRun m required count c all i r
  | missing {c c₁ : Client B M V D W S OFFERS OUT} {all : Bool} {i : Usize} {s s₁ : Slice U8}
      {code : U8} {r : Bool × Client B M V D W S OFFERS OUT}
      (more : i < count)
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok s)
      (span : span_octets s required = ok s₁) (entry : Slice.index_usize s₁ i = ok code)
      (param : Client.parameter asRef cl inst c m code = ok (false, c₁))
      (rest : AcceptableLoopRun m required count c₁ false count r) :
      AcceptableLoopRun m required count c all i r

private theorem loop_to_run (m : Received B) (required : server.config.Span) (count : Usize) :
    ∀ (n : Nat) (c : Client B M V D W S OFFERS OUT) (all : Bool) (i : Usize)
      (r : Bool × Client B M V D W S OFFERS OUT), count.val - i.val = n →
      Client.acceptable_loop asRef cl inst c m required count all i = ok r →
      AcceptableLoopRun asRef cl inst m required count c all i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c all i r hn h
    rw [Client.acceptable_loop] at h
    by_cases hlt : i < count
    · have hilt : i.val < count.val := (UScalar.lt_equiv _ _).1 hlt
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨s₁, hs₁, h⟩ := bind_eq_ok.mp h
      obtain ⟨code, hcode, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨b, c₁⟩, hp, h⟩ := bind_eq_ok.mp h
      cases b with
      | true =>
        obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
        have hv := add_val hi
        have h1 : (1#usize).val = 1 := rfl
        exact .held hlt hs hs₁ hcode hp hi (ih _ (by omega) _ _ _ _ rfl h)
      | false =>
        exact .missing hlt hs hs₁ hcode hp (ih _ (by omega) _ _ _ _ rfl h)
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop_of_run {m : Received B} {required : server.config.Span} {count : Usize}
    {c : Client B M V D W S OFFERS OUT} {all : Bool} {i : Usize}
    {r : Bool × Client B M V D W S OFFERS OUT}
    (run : AcceptableLoopRun asRef cl inst m required count c all i r) :
    Client.acceptable_loop asRef cl inst c m required count all i = ok r := by
  induction run with
  | done hs =>
    rw [Client.acceptable_loop]
    simp only [hs, ↓reduceIte]
  | held hm hs hs₁ hcode hp hi _ ih =>
    rw [Client.acceptable_loop]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hs₁, bind_eq_ok.mpr ⟨_, hcode,
      bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, hi, ih⟩⟩⟩⟩⟩
  | missing hm hs hs₁ hcode hp _ ih =>
    rw [Client.acceptable_loop]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hs₁, bind_eq_ok.mpr ⟨_, hcode,
      bind_eq_ok.mpr ⟨_, hp, ih⟩⟩⟩⟩

/-- The effect lemma of the loop over the required parameters. -/
theorem acceptable_loop_effect (c : Client B M V D W S OFFERS OUT) (m : Received B)
    (required : server.config.Span) (count : Usize) (all : Bool) (i : Usize)
    (r : Bool × Client B M V D W S OFFERS OUT) :
    Client.acceptable_loop asRef cl inst c m required count all i = ok r ↔
      AcceptableLoopRun asRef cl inst m required count c all i r :=
  ⟨loop_to_run asRef cl inst m required count _ c all i r rfl, loop_of_run asRef cl inst⟩

/-- A run of `Client::acceptable`: one constructor per outcome. -/
inductive AcceptableRun (c : Client B M V D W S OFFERS OUT) (m : Received B) (server : U32)
    (lease : Option Duration) : Bool × Client B M V D W S OFFERS OUT → Prop
  | server_refused (serverOk : Client.server_acceptable asRef cl inst c server = ok false) :
      AcceptableRun c m server lease (false, c)
  | lease_refused (serverOk : Client.server_acceptable asRef cl inst c server = ok true)
      (leaseOk : Client.lease_acceptable asRef cl inst c lease = ok false) :
      AcceptableRun c m server lease (false, c)
  | checked {s s₁ : Slice U8} {r : Bool × Client B M V D W S OFFERS OUT}
      (serverOk : Client.server_acceptable asRef cl inst c server = ok true)
      (leaseOk : Client.lease_acceptable asRef cl inst c lease = ok true)
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok s)
      (span : span_octets s c.config.required_offer_parameters = ok s₁)
      (loop : AcceptableLoopRun asRef cl inst m c.config.required_offer_parameters
        (Slice.len s₁) c true 0#usize r) :
      AcceptableRun c m server lease r

/-- The effect lemma of `Client::acceptable`. -/
theorem acceptable_effect (c : Client B M V D W S OFFERS OUT) (m : Received B) (server : U32)
    (lease : Option Duration) (r : Bool × Client B M V D W S OFFERS OUT) :
    Client.acceptable asRef cl inst c m server lease = ok r ↔
      AcceptableRun asRef cl inst c m server lease r := by
  unfold Client.acceptable
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    cases b with
    | false => rw [← ok_inj h]; exact .server_refused hb
    | true =>
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
      cases b1 with
      | false => rw [← ok_inj h]; exact .lease_refused hb hb1
      | true =>
        obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨s₁, hs₁, h⟩ := bind_eq_ok.mp h
        exact .checked hb hb1 hs hs₁ ((acceptable_loop_effect asRef cl inst _ _ _ _ _ _ _).mp h)
  · intro run
    cases run with
    | server_refused hb => exact bind_eq_ok.mpr ⟨_, hb, rfl⟩
    | lease_refused hb hb1 => exact bind_eq_ok.mpr ⟨_, hb, bind_eq_ok.mpr ⟨_, hb1, rfl⟩⟩
    | checked hb hb1 hs hs₁ hl =>
      exact bind_eq_ok.mpr ⟨_, hb, bind_eq_ok.mpr ⟨_, hb1, bind_eq_ok.mpr ⟨_, hs,
        bind_eq_ok.mpr ⟨_, hs₁, (acceptable_loop_effect asRef cl inst _ _ _ _ _ _ _).mpr hl⟩⟩⟩⟩

end DhcpEffect
