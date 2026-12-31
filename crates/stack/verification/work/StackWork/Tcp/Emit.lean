import StackWork.Tcp.Emit.Bounded
import StackWork.Tcp.Facts.Rows
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `emit`

After `prepare` chose a segment, `emit` with an `out` of its length returns
(`tcp_meets_rfc_plus`, its `prepare` field), and its counted run takes at
most `emitBound` (`tcp_emit_bounded`, under the invariant `prepare` keeps). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_emit_work (laws : TcpStorageLaws mem) {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64)
    {hd : _} {s' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    (prepared : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s'))
    (out : Slice U8) (fits : out.length = hd.len.val) {F R E : Nat}
    (hF : ∀ i row, SlotSome mem s' i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s' i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s' i row → ((runsLaw laws).view row.early.rows).length ≤ E) :
    ∃ out' w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s' now out).run = ok (out', w) ∧
      w ≤ emitBound ((owedLaw laws).view s'.owed).length F R E out.length := by
  have meets := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem laws.buf laws.runs
    laws.rows laws.owed config key (cookieKey := cookieKey) (deviceMtu := deviceMtu)
  obtain ⟨o, s₁, es, run, kept, -, chosen, -⟩ := meets.prepare now inv
  have same := run.symm.trans prepared
  simp only [ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨-, -, -, emitted, -, -⟩ := chosen hd rfl
  obtain ⟨s'', out', -, ran, -⟩ := emitted out fits
  obtain ⟨n, hn, -⟩ := rows_count kept
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit.erase mem s₁ now out (s'', out')).mp ran
  exact ⟨(s'', out'), w, hw, (tcp_emit_bounded kept hn hF hR hE now out).run_le hw⟩

end StackWork.Tcp
