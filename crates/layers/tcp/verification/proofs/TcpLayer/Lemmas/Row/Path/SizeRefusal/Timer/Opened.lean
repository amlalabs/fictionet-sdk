import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.OwnOpen

/-! # A live row's log has protocol events or owns its OPEN

A row with a four-tuple whose log has no protocol event is in SYN-SENT
(`RowMatchesInc.phase_eq`): its log is live and not listening, so its latest
OPEN call is an active OPEN (`activeOpen_of_start`), and the log owns that
OPEN (`opened_of_activeOpen`). This is the premise `started` of
`lowersPath_hostReads_eq_any` for the row's last log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- A row with a four-tuple whose log is in `Phase.start` has an active OPEN
as its latest OPEN call. -/
theorem activeOpen_of_start {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (hph : phase inc.agreed inc.proto = .start) :
    activeOpen inc.log = true := by
  have hst_ss : row.state = .SynSent := by
    have h1 : rowPhase row = .start := matched.phase_eq.symm.trans hph
    unfold rowPhase at h1
    cases hst0 : row.state with
    | SynSent => rfl
    | Closed => simp [HasFourTuple, hst0] at four
    | Listen => simp [HasFourTuple, hst0] at four
    | _ => rw [hst0] at h1; simp at h1
  have hnl : listens inc.log = false := (matched.live_sync four).2 hst_ss
  have hlive_c := (matched.live_sync four).1
  have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
  have hany : (entries inc.log).any Entry.openCall = true := by
    unfold connectionLive at hlive_c
    simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive_c
    exact hlive_c.1
  unfold activeOpen
  unfold listens at hnl
  generalize entries inc.log = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filterMap_cons] at hnl ⊢
    cases e with
    | user _ c =>
      cases c with
      | openActive _ _ _ => rfl
      | openPassive _ => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil,
          Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil,
        Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

/-- The last log of a row with a four-tuple has protocol events or owns an
OPEN event. -/
theorem opened_of_matched {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {cookies : Option TcpProtoSpec.Cookie.Tag} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (last : (cs nm).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state) :
    inc.proto ≠ [] ∨ ∃ e ∈ inc.own, e.isOpen = true := by
  by_cases busy : inc.proto = []
  · have hph : phase inc.agreed inc.proto = .start := by rw [busy]; rfl
    exact opened_of_activeOpen reads matched.in_names last (activeOpen_of_start matched four hph)
  · exact Or.inl busy

end TcpLayerSizeRefusal
