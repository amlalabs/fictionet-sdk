import TcpLayer.Effect.Arrive.EcnOff
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.RowMatch
import TcpLayer.Lemmas.Data.EcnRefused
import TcpLayer.Lemmas.Frame.Fields

/-! # What an arrival that is not processed leaves of the agreed options

It keeps them, but for one arrival: the peer's opening SYN again, without ECN, turns ECN off on a
SYN-RECEIVED row (RFC 3168 section 6.1.1.1). `AgreedKept` says so, and `AgreedKept.matches` gives
the match of the row left from the match of the row with its options kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerEcnRefused (refusesEcn ecnRefused_snoc_received ecnMayMark_of_refused ecnRequired_of_refused)
open TcpLayerTopFrame (rowMatchesInc_field rowMatchesInc_ofFields)

set_option autoImplicit false

namespace TcpLayerTopDataArriveRfcCore

variable {deviceMtu : U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}

/-- The arrival `x` keeps the agreed options, or it refuses ECN on a SYN-RECEIVED row that marked
nothing yet, and only ECN goes off. -/
def AgreedKept (row row' : conn.Conn Bf Rn) (inc : Inc Msg) (x : Rx) : Prop :=
  row'.agreed = row.agreed ∨
    (row'.agreed = { row.agreed with ecn := .Off } ∧ row.state = .SynReceived ∧
      ecnRefused (inc.proto ++ [.received x]) = true ∧ ectEver inc.proto = false)

theorem AgreedKept.but_ecn (kept : AgreedKept row row' inc x) :
    ∃ mode, row'.agreed = { row.agreed with ecn := mode } :=
  kept.elim (⟨_, ·⟩) (⟨_, ·.1⟩)

/-- The options after an arrival whose refusal the row takes. -/
theorem AgreedKept.of_refusal {off : Bool} (refusal : off = refusesEcn inc.proto x)
    (agreed : row'.agreed = { row.agreed with ecn := bif off then .Off else row.agreed.ecn })
    (state : row.state = .SynReceived) (unmarked : ectEver inc.proto = false)
    (peers : peerSyns (inc.proto ++ [.received x]) = peerSyns inc.proto) :
    AgreedKept row row' inc x := by
  cases off with
  | false => exact .inl agreed
  | true =>
    exact .inr ⟨agreed, state, by rw [ecnRefused_snoc_received peers, ← refusal, Bool.or_true], unmarked⟩

/-- Once the peer refused ECN, a SYN-RECEIVED row that marked nothing matches with ECN off, whatever
ECE it owes. -/
theorem rowMatchesInc_ecn_off (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (state : row.state = .SynReceived) (refused : ecnRefused inc.proto = true)
    (unmarked : ectEver inc.proto = false) (ece : Bool) :
    RowMatchesInc deviceMtu lwB lwE l nm
      { row with incarnation.agreed.ecn := .Off, incarnation.ecn.ece_owed := ece } inc :=
  rowMatchesInc_ofFields fun f => by
    have old := rowMatchesInc_field matched f
    cases f
    case ecn_sync =>
      intro four
      obtain ⟨_, _, _, _, cwr, once, reduced, hold, mark, ceiling, _⟩ := old four
      have quiet : ¬ (conn.Ecn.Off = .On ∨ row.state = .SynSent) := by simp [state]
      exact ⟨fun marked => by simp [unmarked] at marked,
        fun may => by simp [ecnMayMark_of_refused refused] at may,
        fun must => by simp [ecnRequired_of_refused refused] at must,
        fun on => (quiet on).elim, cwr, once, reduced, hold, mark, ceiling, fun on => (quiet on).elim⟩
    case ecn_setup_syn_ack => exact fun _ on => nomatch on
    case window_probe_sync => exact matched.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl rfl
    all_goals exact old

/-- A part the arrival keeps is kept by the row left with its old options, whatever ECE it owes. -/
theorem same_with_options {p : TcpLayerTopFrame.Part} (kept : p ∉ quietRxParts)
    (same : p ≠ .agreed → p.Same row row') (ece : Bool) :
    p.Same row { row' with incarnation.agreed := row.agreed, incarnation.ecn.ece_owed := ece } := by
  cases p
  case agreed => rfl
  case ecnState => exact absurd (by decide) kept
  all_goals exact same nofun

/-- The row left matches the log with the arrival when the row with its options kept does, for the
ECE the log owes. -/
theorem AgreedKept.matches (kept : AgreedKept row row' inc x)
    (matched : ∀ ece, (row.agreed.ecn = .On ∨ row'.state = .SynSent →
        (eceOn (inc.proto ++ [.received x]) = true ↔ ece = true)) →
      RowMatchesInc deviceMtu lwB lwE l nm
        { row' with incarnation.agreed := row.agreed, incarnation.ecn.ece_owed := ece } inc')
    (sync : row'.agreed.ecn = .On ∨ row'.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true))
    (state : row'.state = row.state) (proto : inc'.proto = inc.proto ++ [.received x]) :
    RowMatchesInc deviceMtu lwB lwE l nm row' inc' := by
  rcases kept with same | ⟨off, synReceived, refused, unmarked⟩
  · have old := matched row'.ecn.ece_owed (by rw [← same]; exact sync)
    rw [← same] at old
    exact old
  · have old := rowMatchesInc_ecn_off (matched _ fun _ => Iff.rfl) (state.trans synReceived)
      (by rw [proto]; exact refused)
      (by rw [proto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]; exact unmarked)
      row'.ecn.ece_owed
    have same : { row.agreed with ecn := .Off } = row'.agreed := off.symm
    change RowMatchesInc deviceMtu lwB lwE l nm
      { row' with incarnation.agreed := { row.agreed with ecn := .Off } } inc' at old
    rw [same] at old
    exact old

/-- The ECE a SYN-RECEIVED row owes after an arrival that is not processed and honors no CE mark:
what it owed, and none once the peer refused ECN. -/
theorem eceOwed_unprocessed (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (state : row.state = .SynReceived) (unprocessed : x.d.action ≠ .process)
    (unmarked : x.d.ceHonored = false) (off : Bool) :
    (TcpEffect.ecnOffIf off row).agreed.ecn = .On ∨ row.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ (TcpEffect.ecnOffIf off row).ecn.ece_owed = true) := by
  intro on
  rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open, unmarked, beq_false_of_ne unprocessed,
    Bool.and_false]
  cases off with
  | true =>
    rcases on with on | sent
    · cases on
    · cases state.symm.trans sent
  | false => exact (matched.ecn_sync (by rw [state]; trivial)).2.2.2.1 on

end TcpLayerTopDataArriveRfcCore
