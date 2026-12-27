import FictionetEngineDhcp.Groups.Client_answer
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_input

/-! # `Client::input`, the one place proofs read it

Form: Run + iff (`SelectingRun`, `InputRun`, `input_effect`).

`input` takes a server's message. One of another transaction changes
nothing. Otherwise the client indexes its options and checks that it names
this client (`Client.identified`); a message that does, the phase takes
(`InputAfter`): SELECTING collects a DHCPOFFER its preferences accept (`SelectingRun`), a
phase with a request outstanding hands it to `Client.answer`, INFORMING takes
a DHCPACK with `Client.inform_ack`, and every other phase ignores it.
`input_effect` states a run as `InputRun`; it is the only proof that
unfolds `Client.input`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- What SELECTING does with a message that names the client. -/
inductive SelectingRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Client B M V D W S OFFERS OUT → Prop
  | other (kind : m.reading.kind ≠ .Offer) : SelectingRun c m c
  | notHost (kind : m.reading.kind = .Offer)
      (host : host_address m.reading.header.yiaddr = ok false) : SelectingRun c m c
  | noServer {c2 : Client B M V D W S OFFERS OUT} (kind : m.reading.kind = .Offer)
      (host : host_address m.reading.header.yiaddr = ok true)
      (word : Client.word asRef cl inst c m 54#u8 = ok (none, c2)) : SelectingRun c m c2
  | refused {c4 : Client B M V D W S OFFERS OUT} (kind : m.reading.kind = .Offer)
      (host : host_address m.reading.header.yiaddr = ok true) (server : U32)
      (c2 : Client B M V D W S OFFERS OUT)
      (word : Client.word asRef cl inst c m 54#u8 = ok (some server, c2))
      (lease : Option Duration) (c3 : Client B M V D W S OFFERS OUT)
      (duration : Client.duration_option asRef cl inst c2 m 51#u8 = ok (lease, c3))
      (accept : Client.acceptable asRef cl inst c3 m server lease = ok (false, c4)) :
      SelectingRun c m c4
  | offered {c' : Client B M V D W S OFFERS OUT} (kind : m.reading.kind = .Offer)
      (host : host_address m.reading.header.yiaddr = ok true) (server : U32)
      (c2 : Client B M V D W S OFFERS OUT)
      (word : Client.word asRef cl inst c m 54#u8 = ok (some server, c2))
      (lease : Option Duration) (c3 : Client B M V D W S OFFERS OUT)
      (duration : Client.duration_option asRef cl inst c2 m 51#u8 = ok (lease, c3))
      (c4 : Client B M V D W S OFFERS OUT)
      (accept : Client.acceptable asRef cl inst c3 m server lease = ok (true, c4))
      (collect : Client.collect asRef cl inst c4 m server = ok c') :
      SelectingRun c m c'

/-- What the phase does with a message that names the client. -/
inductive InputAfter (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B) :
    Client B M V D W S OFFERS OUT → Prop
  | idle (phase : c.phase = .Init ∨ c.phase = .InitReboot ∨ c.phase = .Bound ∨
      c.phase = .Informed ∨ c.phase = .Stopped) : InputAfter c entropy m c
  | selecting {c' : Client B M V D W S OFFERS OUT} (phase : c.phase = .Selecting)
      (select : SelectingRun asRef cl inst c m c') : InputAfter c entropy m c'
  | answered {c' : Client B M V D W S OFFERS OUT}
      (phase : c.phase = .Requesting ∨ c.phase = .Renewing ∨ c.phase = .Rebinding ∨
        c.phase = .Rebooting)
      (answer : Client.answer asRef cl inst EInst c entropy m = ok c') :
      InputAfter c entropy m c'
  | informed {c' : Client B M V D W S OFFERS OUT} (phase : c.phase = .Informing)
      (kind : m.reading.kind = .Ack) (informAck : Client.inform_ack asRef cl inst c m = ok c') :
      InputAfter c entropy m c'
  | informingOther (phase : c.phase = .Informing) (kind : m.reading.kind ≠ .Ack) :
      InputAfter c entropy m c

/-- A run of `Client::input`: one constructor per outcome. -/
inductive InputRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B) :
    Client B M V D W S OFFERS OUT → Prop
  | otherXid (xid : m.reading.header.xid ≠ c.xid) : InputRun c entropy m c
  | unnamed (xid : m.reading.header.xid = c.xid) (payload : Slice U8)
      (asRef_ok : asRef.as_ref m.payload = ok payload) (index : dhcp.Index)
      (build : dhcp.Index.build c.index payload m.reading.overload = ok index)
      (c1 : Client B M V D W S OFFERS OUT)
      (identified : Client.identified asRef cl inst { c with index := index } m = ok (false, c1)) :
      InputRun c entropy m c1
  | named {c' : Client B M V D W S OFFERS OUT} (xid : m.reading.header.xid = c.xid)
      (payload : Slice U8) (asRef_ok : asRef.as_ref m.payload = ok payload) (index : dhcp.Index)
      (build : dhcp.Index.build c.index payload m.reading.overload = ok index)
      (c1 : Client B M V D W S OFFERS OUT)
      (identified : Client.identified asRef cl inst { c with index := index } m = ok (true, c1))
      (after : InputAfter asRef cl inst EInst c1 entropy m c') :
      InputRun c entropy m c'

theorem input_to_run {c : Client B M V D W S OFFERS OUT} {entropy : E} {m : Received B}
    {r : Client B M V D W S OFFERS OUT}
    (h : Client.input asRef cl inst EInst c entropy m = ok r) :
    InputRun asRef cl inst EInst c entropy m r := by
  unfold Client.input at h
  by_cases hx : m.reading.header.xid = c.xid
  · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨b, c1⟩, hid, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .unnamed hx s hs i hi c1 hid
    · simp only [↓reduceIte] at h
      refine .named hx s hs i hi c1 hid ?_
      cases hp : c1.phase with
      | Init | InitReboot | Bound | Informed | Stopped =>
        simp only [hp] at h
        rw [← ok_inj h]
        exact .idle (by simp [hp])
      | Requesting | Renewing | Rebinding | Rebooting =>
        simp only [hp] at h
        exact .answered (by simp [hp]) h
      | Informing =>
        simp only [hp] at h
        cases hk : m.reading.kind with
        | Ack =>
          simp only [hk] at h
          exact .informed hp hk h
        | Discover | Offer | Request | Decline | Nak | Release | Inform =>
          simp only [hk] at h
          rw [← ok_inj h]
          exact .informingOther hp (by simp [hk])
      | Selecting =>
        simp only [hp] at h
        refine .selecting hp ?_
        cases hk : m.reading.kind with
        | Offer =>
          simp only [hk] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            rw [← ok_inj h]
            exact .notHost hk hb1
          · simp only [↓reduceIte] at h
            obtain ⟨⟨o, c2⟩, hw, h⟩ := bind_eq_ok.mp h
            rw [uncurry_apply_pair] at h
            cases o with
            | none =>
              rw [← ok_inj h]
              exact .noServer hk hb1 hw
            | some s1 =>
              obtain ⟨⟨ls, c3⟩, hd, h⟩ := bind_eq_ok.mp h
              rw [uncurry_apply_pair] at h
              obtain ⟨⟨acc, c4⟩, ha, h⟩ := bind_eq_ok.mp h
              rw [uncurry_apply_pair] at h
              cases acc
              · simp only [Bool.false_eq_true, ↓reduceIte] at h
                rw [← ok_inj h]
                exact .refused hk hb1 s1 c2 hw ls c3 hd ha
              · simp only [↓reduceIte] at h
                exact .offered hk hb1 s1 c2 hw ls c3 hd c4 ha h
        | Discover | Request | Decline | Ack | Nak | Release | Inform =>
          simp only [hk] at h
          rw [← ok_inj h]
          exact .other (by simp [hk])
  · simp only [bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .otherXid hx

theorem input_of_run {c : Client B M V D W S OFFERS OUT} {entropy : E} {m : Received B}
    {r : Client B M V D W S OFFERS OUT} (run : InputRun asRef cl inst EInst c entropy m r) :
    Client.input asRef cl inst EInst c entropy m = ok r := by
  unfold Client.input
  cases run with
  | otherXid hx => simp [hx]
  | unnamed hx s hs i hi _ hid =>
    simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨s, hs, bind_eq_ok.mpr ⟨i, hi, bind_eq_ok.mpr ⟨(false, _), hid, rfl⟩⟩⟩
  | named hx s hs i hi c1 hid after =>
    simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine bind_eq_ok.mpr ⟨s, hs, bind_eq_ok.mpr ⟨i, hi, bind_eq_ok.mpr ⟨(true, c1), hid, ?_⟩⟩⟩
    rw [uncurry_apply_pair]
    simp only [↓reduceIte]
    cases after with
    | idle hp => rcases hp with hp | hp | hp | hp | hp <;> simp only [hp]
    | selecting hp sel =>
      simp only [hp]
      cases sel with
      | other hk => cases hk' : m.reading.kind <;> first | rfl | exact absurd hk' hk
      | notHost hk hb1 => simp only [hk, hb1, bind_ok, Bool.false_eq_true, ↓reduceIte]
      | noServer hk hb1 hw => simp only [hk, hb1, bind_ok, ↓reduceIte, hw, uncurry_apply_pair]
      | refused hk hb1 _ _ hw _ _ hd ha =>
        simp only [hk, hb1, bind_ok, ↓reduceIte, hw, hd, ha, uncurry_apply_pair,
          Bool.false_eq_true]
      | offered hk hb1 _ _ hw _ _ hd _ ha hc =>
        simp only [hk, hb1, bind_ok, ↓reduceIte, hw, hd, ha, uncurry_apply_pair]
        exact hc
    | answered hp ha => rcases hp with hp | hp | hp | hp <;> simp only [hp] <;> exact ha
    | informed hp hk hia =>
      simp only [hp, hk]
      exact hia
    | informingOther hp hk =>
      simp only [hp]
      cases hk' : m.reading.kind <;> first | rfl | exact absurd hk' hk

/-- The effect lemma of `Client::input`. -/
theorem input_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (r : Client B M V D W S OFFERS OUT) :
    Client.input asRef cl inst EInst c entropy m = ok r ↔
      InputRun asRef cl inst EInst c entropy m r :=
  ⟨input_to_run asRef cl inst EInst, input_of_run asRef cl inst EInst⟩

end DhcpEffect
