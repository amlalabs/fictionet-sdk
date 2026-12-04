import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopRecoverable: lists of host events: names, subLog and the close origin -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## Lists of host events -/

theorem names_append (l₁ l₂ : List (HostEv Message)) :
    names (l₁ ++ l₂) = names l₁ ++ names l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [names, ih]

theorem subLog_append (n : Nat) (l₁ l₂ : List (HostEv Message)) :
    subLog n (l₁ ++ l₂) = subLog n l₁ ++ subLog n l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn m x => by_cases h : m = n <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem subLog_conn (n nm : Nat) (x : Tagged Message) :
    subLog n [HostEv.conn nm x] = if nm = n then [x] else [] := by
  by_cases h : nm = n <;> simp [subLog, h]

theorem mem_subLog {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, y ∈ subLog n L → HostEv.conn n y ∈ L
  | [], h => by simp [subLog] at h
  | e :: rest, h => by
    cases e with
    | conn m x =>
      by_cases hm : m = n
      · subst hm
        simp only [subLog, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_subLog h)
      · simp only [subLog, hm, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (mem_subLog h)
    | _ =>
      simp only [subLog] at h
      exact List.mem_cons_of_mem _ (mem_subLog h)

private theorem wire_close_mem_of_toHostLog {nm : Nat} {tag : Tagged Message} {t : Nat}
    (shape : tag.ev = .entry (.wire (.closeRequested t))) :
    ∀ (l : List (CallsEv Message)), HostEv.conn nm tag ∈ toHostLog l →
      CallsEv.host (.conn nm tag) ∈ l := by
  rcases tag with ⟨pair, opens, event⟩
  dsimp only at shape
  subst event
  intro l
  induction l with
  | nil => intro member; cases member
  | cons entry rest ih =>
    intro member
    cases entry <;> simp [toHostLog] at member
    case host record =>
      rcases member with equal | tail
      · exact List.mem_cons.mpr (Or.inl (congrArg CallsEv.host equal))
      · exact List.mem_cons_of_mem _ (ih tail)
    all_goals exact List.mem_cons_of_mem _ (ih member)

/-- The call log projection never introduces a wire-form CLOSE request. -/
theorem wire_close_origin_of_calls {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {inc : Inc Message} {t : Nat}
    (reads : HostReads cfgOf secret tolerance cfg (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l)) (present : inc ∈ cs nm)
    (wireClose : Entry.wire (.closeRequested t) ∈ entries inc.log) :
    ∃ tag, CallsEv.host (.conn nm tag) ∈ l ∧ tag.ev = .entry (.wire (.closeRequested t)) := by
  obtain ⟨tag, member, shape⟩ :=
    TcpLayerTopHandshakeHostLog.wire_close_origin (reads.1 nm named) present wireClose
  exact ⟨tag, wire_close_mem_of_toHostLog shape l (mem_subLog member), shape⟩

#print axioms wire_close_origin_of_calls

variable {M Bf Rn Rw Ow : Type}

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv in
/-- An ESTABLISHED row's active incarnation has no CLOSE request when the
native call history uses the application entry for CLOSE. -/
theorem established_no_close_requested
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l i row inc) (established : row.state = .Established)
    (rel : TcpTopRel mem laws config key s l h) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  obtain ⟨slot, _, last, matched⟩ := active
  have tuple : HasFourTuple row.state := by rw [established]; trivial
  have fin := rows.est_fin_none i row slot established
  apply matched.no_close_requested_of_fin_none tuple fin
  intro t wire
  have record := reads.1 _ matched.in_names
  obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.wire_close_origin record
    (List.mem_of_getLast? last) wire
  exact rel.no_wire_close _ tag t (mem_subLog member) shape

#print axioms established_no_close_requested

theorem subLog_of_mem {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, HostEv.conn n y ∈ L → y ∈ subLog n L
  | [], h => by cases h
  | e :: rest, h => by
    rcases List.mem_cons.1 h with rfl | hr
    · simp [subLog]
    · cases e with
      | conn m z =>
        by_cases hm : m = n
        · simp only [subLog, hm, ↓reduceIte]; exact List.mem_cons_of_mem _ (subLog_of_mem hr)
        · simp only [subLog, hm, ↓reduceIte]; exact subLog_of_mem hr
      | _ => simp only [subLog]; exact subLog_of_mem hr

theorem subLog_take_length_le (n : Nat) (L : List (HostEv Message)) (i : Nat) :
    (subLog n (L.take i)).length ≤ (subLog n L).length := by
  conv_rhs => rw [← List.take_append_drop i L, subLog_append]
  simp

theorem awaitsAt_snoc (n nm : Nat) (x : Tagged Message) (L : List (HostEv Message))
    (hx : x.ev.isOpen = false) :
    awaitsAt n (L ++ [HostEv.conn nm x]) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_conn]
  split
  · simp [List.filterMap_append, hx]
  · simp

end TcpLayerTopRecoverable
