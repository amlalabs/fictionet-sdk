import StackWork.Tcp.Unsent.Bounded
import StackWork.Tcp.Facts.Rows
import TcpLayer.Top.Calls.InvSteps

/-! # The work of `unsent`

After `prepare` chose a segment, `unsent` returns (`unsent_step`), and its counted run takes at most `unsentBound`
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
    (prepared : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, s'))
    (why : fictionet_interface_datagrams.SendRefusal) {F R : Nat}
    (hF : ∀ i row, SlotSome mem s' i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s' i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) :
    ∃ s'' w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s' now why).run = ok (s'', w) ∧
      w ≤ unsentBound ((owedLaw laws).view s'.owed).length F R := by
  obtain ⟨_, kept⟩ := TcpLayerTopAssemblyDischarges.prepare_keeps inv prepared
  obtain ⟨s'', ran, -⟩ := TcpLayerTopAssemblyDischarges.unsent_step inv prepared why
  obtain ⟨n, hn, -⟩ := rows_count kept
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent.erase mem s' now why s'').mp ran
  exact ⟨s'', w, hw, (tcp_unsent_bounded kept hn hF hR now why).run_le hw⟩

end StackWork.Tcp
