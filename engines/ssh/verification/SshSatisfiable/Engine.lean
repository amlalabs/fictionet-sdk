import SshSatisfiable.Write
import SshSatisfiable.Config

/-! The example engine, and the theorem that it meets every obligation.

The engine's state is the configuration with the spec's `State`; its step
takes, for each input, a transition of the spec's own `Transition`
relation when one exists, and refuses the input (returns `none`) when none
does. So it accepts exactly the inputs the spec allows, with the spec's
observations. Below it, the adapter reads the client's identification
line with `recvClientIdent`, decodes each payload in the engine's decoding
context, reads the client's packets with `payloads` (`Read`) and writes the
transport outputs with `writeOuts` (`Write`). -/

namespace SshSpec.Satisfiable

open Ssh SshSpec SshSpec.Interface

/-- RFC 4253 section 4.2: the example requires CR before LF. -/
def identMode : IdentMode := .strict

/-- The client's identification line: delivered when it follows the sender
rules, otherwise `invalidIdentification`; nothing while the line is
incomplete. -/
noncomputable def identifyOf (b : Bytes) : Option (Input × Bytes) :=
  match recvClientIdent identMode b with
  | .ok (v, rest) =>
    if cdecide v.SendValid then some (.peerIdentification v, rest)
    else some (.invalidIdentification, rest)
  | .error .incomplete => none
  | .error _ => some (.invalidIdentification, [])

/-- One received payload: the discarded wrong guess as IGNORE (the engine
does not interpret it), any other payload as the message it decodes to in
the engine's context, or a protocol error. -/
def deliverOf (s : State) (b : Bytes) : Input :=
  if skipping s then .receive ⟨.ignore [], b⟩
  else match decodeMsg (recvCtx s b) b with
    | .ok m => .receive ⟨m, b⟩
    | .error _ => .transportError SSH_DISCONNECT_PROTOCOL_ERROR

open Classical in
/-- A transition of the spec for this input, if any. -/
noncomputable def stepOf (cs : Config × State) (i : Input) : Option (Observation × (Config × State)) :=
  if h : ∃ o t, Transition cs.1 cs.2 i o t then
    some (Classical.choose h, (cs.1, Classical.choose (Classical.choose_spec h)))
  else none

/-- The example engine. -/
noncomputable def impl : Engine (Config × State) where
  start c := (c, initial c)
  step := stepOf
  view cs := cs.2
  identify := identifyOf
  payloads := payloads
  deliver := deliverOf
  write := writeOuts

theorem reachable_config {c : Config} {cs : Config × State} (h : Engine.Reachable impl c cs) :
    cs.1 = c := by
  induction h with
  | start => rfl
  | step _ hs ih =>
    simp only [impl, stepOf] at hs
    split at hs
    · cases hs; exact ih
    · cases hs

theorem stepOf_spec {cs : Config × State} {i : Input} {o : Observation} {cs' : Config × State}
    (h : stepOf cs i = some (o, cs')) : Transition cs.1 cs.2 i o cs'.2 ∧ cs'.1 = cs.1 := by
  unfold stepOf at h
  split at h
  · rename_i hex
    cases h
    exact ⟨Classical.choose_spec (Classical.choose_spec hex), rfl⟩
  · cases h

theorem identifyOf_ok (b : Bytes) : IdentInput identMode b (identifyOf b) := by
  unfold identifyOf
  cases hr : recvClientIdent identMode b with
  | ok res =>
    obtain ⟨v, rest⟩ := res
    simp only [IdentInput, hr]
    by_cases hv : v.SendValid
    · rw [ite_eq_left (cdecide_iff.mpr hv)]
      exact ⟨rfl, Or.inl ⟨hv, rfl⟩⟩
    · rw [ite_eq_right (fun h => hv (cdecide_iff.mp h))]
      exact ⟨rfl, Or.inr ⟨hv, rfl⟩⟩
  | error e =>
    cases e with
    | incomplete => exact hr
    | _ => simp [IdentInput, hr]

theorem deliverOf_ok (s : State) (b : Bytes) : PayloadInput s b (deliverOf s b) := by
  unfold deliverOf
  cases hs : skipping s
  · simp only [Bool.false_eq_true, ite_false]
    cases hd : decodeMsg (recvCtx s b) b with
    | ok m => exact ⟨rfl, Or.inr hd⟩
    | error e => exact ⟨hs, rfl, Or.inl ⟨e, hd⟩⟩
  · simp only [ite_true]
    exact ⟨rfl, Or.inl hs⟩

/-- Every obligation of the SSH engine spec, for the example configuration. -/
theorem obligations :
    Obligations toyPrims identMode ownLimits defaultPeerLimits config impl where
  start _ := rfl
  step _ st i o st' hr hs := by
    have h := stepOf_spec hs
    rw [reachable_config hr] at h
    exact h.1
  accepts _ st i o t hr ht := by
    show (stepOf st i).isSome = true
    unfold stepOf
    rw [dite_eq_left ⟨o, t, by rw [reachable_config hr]; exact ht⟩]
    rfl
  services := services
  limits := ⟨le_refl _, le_refl _⟩
  identify := identifyOf_ok
  deliver := deliverOf_ok
  readSound mats kexes ig wire h := readSound mats kexes ig wire h
  readComplete mats kexes ig wire h := readComplete mats kexes ig wire h
  readPrefix := readPrefix
  write outs h := write_ok defaultPeerLimits outs h
  writePrefix := writePrefix

/-! ## The protocol's codec obligations -/

open Classical in
/-- A value with property `p`, if there is one. -/
noncomputable def cchoose {α : Type} (p : α → Prop) : Option α :=
  if h : ∃ x, p x then some (Classical.choose h) else none

theorem cchoose_spec {α : Type} {p : α → Prop} {x : α} (h : cchoose p = some x) : p x := by
  unfold cchoose at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem cchoose_isSome {α : Type} {p : α → Prop} (h : ∃ x, p x) : (cchoose p).isSome = true := by
  unfold cchoose
  rw [dite_eq_left h]
  rfl

/-- The example codec. -/
noncomputable def codecImpl : Ssh.Interface.Codec where
  recvClientIdent := Ssh.recvClientIdent
  recvServerIdent := Ssh.recvServerIdent
  identLine i := if cdecide i.SendValid then some (identLine i) else none
  receive ctx b := match decodeMsg ctx b with
    | .ok m => .accept m
    | .error e => .reject e
  encode ctx side m := if cdecide (MaySendIn ctx side m) then some (encodeMsg m) else none
  framePacket f peerMax seq payload pool :=
    (cchoose (fun n => SendPacket f peerMax seq payload (unencryptedPacket payload (pool.take n))
        (f.mac seq (unencryptedPacket payload (pool.take n))))).map
      (fun n => (unencryptedPacket payload (pool.take n),
        f.mac seq (unencryptedPacket payload (pool.take n))))
  openPacket f limit seq unenc mac :=
    cchoose (fun payload => RecvPacketForm f limit seq payload unenc mac)
  cipher a key iv := a.cipher toyPrims key iv
  mac a key seq unenc := a.compute toyPrims key seq unenc

theorem codecObligations : Ssh.Interface.CodecObligations toyPrims codecImpl where
  recvClientIdent _ _ := rfl
  recvServerIdent _ _ := rfl
  identLineSound i b h := by
    simp only [codecImpl] at h
    split at h
    · rename_i hv
      cases h
      exact ⟨cdecide_iff.mp hv, rfl⟩
    · cases h
  identLineComplete i hv := by
    simp only [codecImpl]
    rw [ite_eq_left (cdecide_iff.mpr hv)]
    rfl
  receive ctx b := by
    simp only [codecImpl]
    cases hd : decodeMsg ctx b with
    | ok m => exact hd
    | error e => exact hd
  encodeSound ctx side m b h := by
    simp only [codecImpl] at h
    split at h
    · rename_i hv
      cases h
      exact ⟨cdecide_iff.mp hv, rfl⟩
    · cases h
  encodeComplete ctx side m hv := by
    simp only [codecImpl]
    rw [ite_eq_left (cdecide_iff.mpr hv)]
  frameSound f peerMax seq payload pool u m h := by
    simp only [codecImpl, Option.map_eq_some_iff] at h
    obtain ⟨n, hn, he⟩ := h
    cases he
    exact cchoose_spec (p := fun n => SendPacket f peerMax seq payload
      (unencryptedPacket payload (pool.take n)) (f.mac seq (unencryptedPacket payload (pool.take n)))) hn
  framePadding f peerMax seq payload pool u m h := by
    simp only [codecImpl, Option.map_eq_some_iff] at h
    obtain ⟨n, _, he⟩ := h
    cases he
    exact ⟨n, rfl⟩
  frameComplete f peerMax seq payload pool hmac hpool hex := by
    obtain ⟨u, m, hs⟩ := hex
    simp only [codecImpl, Option.isSome_map]
    exact cchoose_isSome (Ssh.Interface.sendPacket_pool hmac hs pool hpool)
  openSound f limit seq unenc mac payload h :=
    cchoose_spec (p := fun payload => RecvPacketForm f limit seq payload unenc mac) h
  openComplete f limit seq unenc mac hex := cchoose_isSome hex
  encrypt _ _ _ _ := rfl
  decrypt _ _ _ _ := rfl
  mac _ _ _ _ := rfl

/-! ## The whole spec at once -/

/-- The example's configuration is valid, its engine meets every obligation
of the engine spec, and its codec meets every obligation of the protocol
spec, all under the same primitives. -/
theorem satisfiable :
    config.Valid ∧ Obligations toyPrims identMode ownLimits defaultPeerLimits config impl ∧
      Ssh.Interface.CodecObligations toyPrims codecImpl :=
  ⟨config_valid, obligations, codecObligations⟩

#print axioms satisfiable

end SshSpec.Satisfiable
