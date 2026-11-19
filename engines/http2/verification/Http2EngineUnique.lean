import Http2EngineSteps

/-! # The relation determines the spec state

`Represents bytes x a` fixes every field of `a` from the engine `x`: the
connection's fields and the limits are read from `x` directly; the queues
are the lists their rings hold, and a ring holds one list; the stream
records and the content are finite maps that store no default value
(`FiniteNormal`), fixed by their lookups. So the engine's spec state is a
function of the engine (`view`), as `Interface.Engine.view` requires.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView
open Http2Spec Http2Spec.Interface

namespace Http2EngineUnique

variable {B : Type}

/-- A ring holds one list. -/
theorem ring_unique {T : Type} {r : Fifo T} {xs ys : List T} (h : RingHolds r xs)
    (h' : RingHolds r ys) : xs = ys := by
  apply List.ext_getElem (by rw [← h.len, ← h'.len])
  intro i hi hi'
  have e := (h.items i hi).symm.trans (h'.items i hi')
  simpa using e

/-- An octet ring holds one list. -/
theorem octets_unique {r : Octets} {xs ys : List U8} (h : OctetsHold r xs)
    (h' : OctetsHold r ys) : xs = ys := by
  apply List.ext_getElem (by rw [← h.len, ← h'.len])
  intro i hi hi'
  have e := (h.items i hi).symm.trans (h'.items i hi')
  simpa using e

/-- Two finite maps that store no default value and agree on every lookup
are equal. -/
theorem normal_unique {V : Type} [Inhabited V] {r r' : Records V} (h : FiniteNormal r)
    (h' : FiniteNormal r') (e : ∀ k, r k = r' k) : r = r' := by
  obtain ⟨m, rfl, hn⟩ := h
  obtain ⟨m', rfl, hn'⟩ := h'
  congr 1
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  have ek := e k
  simp only [Records.get, Std.ExtTreeMap.getD_eq_getD_getElem?] at ek
  cases a : m[k]? with
  | none =>
    cases b : m'[k]? with
    | none => rfl
    | some v' => rw [a, b] at ek; exact absurd ek.symm (hn' k v' b)
  | some v =>
    cases b : m'[k]? with
    | none => rw [a, b] at ek; exact absurd ek (hn k v a)
    | some v' => rw [a, b] at ek; simp only [Option.getD_some] at ek; rw [ek]

/-- The relation determines the spec state. -/
theorem Represents.unique {bytes : B → List UInt8} {x : Conn B} {a a' : Interface.State}
    (h : Represents bytes x a) (h' : Represents bytes x a') : a = a' := by
  have fStreams : a.engine.streams = a'.engine.streams :=
    normal_unique h.records.1 h'.records.1 (fun k => (h.records.2 k).trans (h'.records.2 k).symm)
  have fContent : a.content = a'.content :=
    normal_unique h.content.1 h'.content.1 (fun k => (h.content.2 k).trans (h'.content.2 k).symm)
  have fUnacked : a.engine.unacked = a'.engine.unacked ∧
      a.engine.unackedEntries = a'.engine.unackedEntries := by
    obtain ⟨us, hus, e1, e2⟩ := h.unacked
    obtain ⟨us', hus', e1', e2'⟩ := h'.unacked
    obtain rfl := ring_unique hus hus'
    exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
  have fStamps : a.engine.settingsSentAt = a'.engine.settingsSentAt := by
    obtain ⟨ts, hts, e1⟩ := h.stamps
    obtain ⟨ts', hts', e1'⟩ := h'.stamps
    obtain rfl := ring_unique hts hts'
    exact e1.trans e1'.symm
  have fWire : a.wire = a'.wire := by
    obtain ⟨ws, os, fs, hws, hos, hfs, e1, -⟩ := h.wire
    obtain ⟨ws', os', fs', hws', hos', hfs', e1', -⟩ := h'.wire
    obtain rfl := ring_unique hws hws'
    obtain rfl := octets_unique hos hos'
    obtain rfl := ring_unique hfs hfs'
    exact e1.trans e1'.symm
  have fEvents : a.events = a'.events := by
    obtain ⟨es, os, fs, is, hes, hos, hfs, his, e1, -⟩ := h.events
    obtain ⟨es', os', fs', is', hes', hos', hfs', his', e1', -⟩ := h'.events
    obtain rfl := ring_unique hes hes'
    obtain rfl := octets_unique hos hos'
    obtain rfl := ring_unique hfs hfs'
    obtain rfl := ring_unique his his'
    exact e1.trans e1'.symm
  have fFields : a.processFields = a'.processFields := by
    obtain ⟨bs, hbs, e1⟩ := h.processFields
    obtain ⟨bs', hbs', e1'⟩ := h'.processFields
    obtain rfl := ring_unique hbs hbs'
    exact e1.trans e1'.symm
  rcases a with ⟨⟨⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases a' with ⟨⟨⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only [Interface.State.mk.injEq, Connection.mk.injEq]
  exact ⟨⟨h.role.trans h'.role.symm, fStreams, h.localHigh.trans h'.localHigh.symm,
    h.remoteHigh.trans h'.remoteHigh.symm, h.peerSettings.trans h'.peerSettings.symm,
    h.localSettings.trans h'.localSettings.symm, fUnacked.1, h.waiting.trans h'.waiting.symm,
    h.sendWindow.trans h'.sendWindow.symm, h.recvWindow.trans h'.recvWindow.symm,
    h.owed.trans h'.owed.symm, h.prefaceReceived.trans h'.prefaceReceived.symm,
    h.failure.trans h'.failure.symm, h.goawaySent.trans h'.goawaySent.symm,
    h.goawayReceived.trans h'.goawayReceived.symm,
    h.transportClosed.trans h'.transportClosed.symm, h.pings.trans h'.pings.symm,
    h.block.trans h'.block.symm, h.settingsAcked.trans h'.settingsAcked.symm,
    h.now.trans h'.now.symm, h.rtt.trans h'.rtt.symm,
    h.settingsDelay.trans h'.settingsDelay.symm, fStamps,
    h.firstGoawayAt.trans h'.firstGoawayAt.symm, fUnacked.2,
    h.reservedLimit.trans h'.reservedLimit.symm, h.pingClosed.trans h'.pingClosed.symm,
    h.settingsLimit.trans h'.settingsLimit.symm⟩,
    h.authorities.trans h'.authorities.symm, fWire, fEvents, fFields,
    h.fragments.1.trans h'.fragments.1.symm, fContent,
    h.prefaceDrained.trans h'.prefaceDrained.symm, h.outputLimit.trans h'.outputLimit.symm,
    h.blockLimit.trans h'.blockLimit.symm, h.streamLimit.trans h'.streamLimit.symm,
    h.receiveLimit.trans h'.receiveLimit.symm, h.outputByteLimit.trans h'.outputByteLimit.symm⟩

#print axioms Represents.unique

open Classical in
/-- The spec state an engine stands for: the one the relation gives, when
there is one. -/
noncomputable def view (bytes : B → List UInt8) (x : Conn B) : Interface.State :=
  if h : ∃ a, Represents bytes x a then h.choose else { engine := { role := .client } }

theorem view_eq {bytes : B → List UInt8} {x : Conn B} {a : Interface.State}
    (h : Represents bytes x a) : view bytes x = a := by
  have hex : ∃ a, Represents bytes x a := ⟨a, h⟩
  unfold view
  split
  · rename_i hh; exact Represents.unique hh.choose_spec h
  · exact absurd hex (by assumption)

#print axioms view_eq

end Http2EngineUnique
