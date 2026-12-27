import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Lemmas.Row.TsStamped
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import RfcFormTcpReading

/-! # The row a SET leaves (`setStamp`)

`host_set` applies the setting (`apply_setting`), then seats the timestamp
offset when the setting turns the Timestamps offer on for a row with both ends
(`setStamp`). `setStamp_stamped` says what that answers; `RowStepOk.stamp`
carries the step's facts to the stamped row; `TsOffsetSync.setting` gives the
row its `TsOffsetSync`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerHostSet TcpLayerTsStamped TcpLayerTopInv TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

namespace TcpLayerTopHandshakeStatusSet

variable {B E : Type}

theorem setStamp_stamped (key : Std.Array U8 32#usize) (row : conn.Conn B E)
    (setting : fictionet_interface_streams.tcp.TcpSetting) :
    ∃ row', setStamp key row setting = ok row' ∧ Stamped key row row' (takesOffset row setting) := by
  unfold setStamp
  exact seat_stamped key row (takesOffset row setting)

/-- A step's facts hold of the row with its offset seated. -/
theorem RowStepOk.stamp {key : Std.Array U8 32#usize} {row row1 row2 : conn.Conn B E}
    {t : Nat} {cond : Bool} (h : RowStepOk row row1 t) (st : Stamped key row1 row2 cond) :
    RowStepOk row row2 t := by
  obtain ⟨_, rfl⟩ := st.rest
  exact { h with preserves := { h.preserves with send_cold := h.preserves.send_cold } }

/-- A SET keeps `TsOffsetSync`: a row that may use Timestamps after it either took the
offset of its ends or may use them before it. -/
theorem _root_.TcpLayerTopInv.TsOffsetSync.setting {key : Std.Array U8 32#usize}
    {row row1 row2 : conn.Conn B E} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (h : TsOffsetSync key row) (wf : SettingWf { row with now := row1.now } row1 setting)
    (st : Stamped key row1 row2 (takesOffset row1 setting)) : TsOffsetSync key row2 := by
  cases takes : takesOffset row1 setting
  · rw [st.kept takes]
    refine h.frame (fun four => by rw [wf.preserves.state] at four; exact four) (fun may => ?_)
      wf.preserves.ends
      wf.ts_offset_eq
    rcases may with on | ⟨synSent, offered⟩
    · exact Or.inl (by rw [← on, wf.preserves.agreed])
    · refine Or.inr ⟨wf.preserves.state.symm.trans synSent, wf.syn_offer_le ?_ offered⟩
      rintro rfl
      have state : row1.incarnation.state = .SynSent := synSent
      simp [takesOffset, state] at takes
  · exact st.tsOffsetSync_of_seated takes

/-- A SET with no RFC-visible call takes no offset. -/
theorem takesOffset_of_local {row : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (local_ : tcpSettingAsk setting = .setLocal) : takesOffset row setting = false := by
  cases setting with
  | Timestamps on => simp [tcpSettingAsk] at local_
  | _ => rfl

end TcpLayerTopHandshakeStatusSet
