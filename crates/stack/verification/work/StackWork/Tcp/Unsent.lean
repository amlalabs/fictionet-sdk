import StackWork.Tcp.Unsent.Bounded
import StackWork.Tcp.Facts.Rows
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `unsent`

After `prepare` chose a segment, `unsent` returns (`tcp_meets_rfc_plus`, its
`prepare` field), and its counted run takes at most `unsentBound`
(`tcp_unsent_bounded`, under the invariant `prepare` keeps). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_unsent_work (laws : TcpStorageLaws mem) {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64)
    {hd : _} {s' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    (prepared : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s'))
    (why : fictionet_interface_datagrams.SendRefusal) {F R : Nat}
    (hF : ∀ i row, SlotSome mem s' i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s' i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) :
    ∃ s'' w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s' now why).run = ok (s'', w) ∧
      w ≤ unsentBound ((owedLaw laws).view s'.owed).length F R := by
  have meets := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem laws.buf laws.runs
    laws.rows laws.owed config key (cookieKey := cookieKey) (deviceMtu := deviceMtu)
  obtain ⟨o, s₁, es, run, kept, -, chosen, -⟩ := meets.prepare now inv
  have same := run.symm.trans prepared
  simp only [ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨-, -, -, -, dropped, -⟩ := chosen hd rfl
  obtain ⟨s'', -, ran, -⟩ := dropped why
  obtain ⟨n, hn, -⟩ := rows_count kept
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent.erase mem s₁ now why s'').mp ran
  exact ⟨s'', w, hw, (tcp_unsent_bounded kept hn hF hR now why).run_le hw⟩

end StackWork.Tcp
