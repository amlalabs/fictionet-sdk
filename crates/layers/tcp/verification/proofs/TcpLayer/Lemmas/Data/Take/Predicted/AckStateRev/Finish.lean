import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRoute
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTailInv
import TcpLayer.Lemmas.Data.Take.Predicted.HostAckStateTotal

/-! # The end of the pure-ACK branch outside ESTABLISHED, read backwards

`ack_state_rev_finish`: `arrive_open_general` answered, so `takeGeneral`
answers the row it reads (`take_general_ack_state_total`,
`take_general_ack_state_run`), and the branch's host reads as that answer.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedStateAck

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedHostAckState
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The end of `ack_state_route_rev`'s taken branch, in a declaration of its
own: `arrive_open_general` answered `X'`, so `takeGeneral` from `s1` answers
(`take_general_ack_state_total`) the row `take_general_ack_state_run` reads,
and the branch's host, the row `X'` filed, reads as that answer. -/
theorem ack_state_rev_finish {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s1 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now1 : U64)
    (hs1clk : s1.clock = now1)
    (hs1rep : s1.reports_owed = s.reports_owed) (hs1adv : s1.advice_owed = s.advice_owed)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (seg : arrive.Seg) (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (back back2 : Option (conn.Conn Bf Rn) → Rw)
    (hslot : SlotSome mem s1 at_ row) (hslot0 : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back))
    (hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row)) at_ =
      ok (some row, back2))
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hst : AckState row.incarnation.state) (ack : U64)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlu : seq.lift_seq row.incarnation.send.una seg.ack = ok ack)
    (hlt : row.incarnation.send.una < ack)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (X : conn.Conn Bf Rn)
    (hgen : arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (.None, X))
    (hwaited : TcpEffect.waitedRow X = X)
    {v : Option Arrived × Tcp M Bf Rn Rw Ow}
    (hv : v = (some (Arrived.Row at_), if X.reports.pending then
      { ({ s1 with rows := back (some row) } : Tcp M Bf Rn Rw Ow) with
        rows := back2 (some X), reports_owed := true }
      else { ({ s1 with rows := back (some row) } : Tcp M Bf Rn Rw Ow) with rows := back2 (some X) }))
    {sp dp : U16} {k : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)}
    (hk_some : ∀ a s2, k (some a, s2) = (do
      let s3 ← TcpLayerFlow.afterPredicted mem s1 net sp dp at_ a s2
      ok (a, s3)))
    {arr : Arrived} {sf : Tcp M Bf Rn Rw Ow} (hkv : k v = ok (arr, sf)) :
    ∃ s0 sg, TcpObsEq mem s0 s1 ∧ TcpEffect.takeGeneral mem s0 net bytes sy traffic now1 mtu = ok (arr, sg) ∧
      TcpObsEq mem { sf with flows := sg.flows } sg := by
  obtain ⟨sgX, htgX⟩ := take_general_ack_state_total mem laws s1 net bytes sy traffic unmarked now1 d seg at_ row ack X
    hs1clk hdec hsg hflg hlu hlt hfind hslot hst hquiet hfar hsack hgen
  obtain ⟨rep, X2, hgen2, hpost⟩ := take_general_ack_state_run mem laws s1 net bytes sy traffic unmarked now1 d seg at_ row ack
    _ _ hs1clk hdec hsg hflg hlu hlt hfind hslot hst hquiet hfar hsack htgX
  rw [hgen] at hgen2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hgen2)
  obtain ⟨-, rows2, hsg', hcnt2, hrow2, hother2⟩ := hpost rfl
  rw [hwaited] at hrow2
  rw [hv, hk_some] at hkv
  obtain ⟨s3, hs3, hkv'⟩ := bind_ok_inv hkv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hkv')
  refine ⟨s1, sgX, TcpObsEq.refl mem s1, htgX, ?_⟩
  obtain ⟨hcA, hrA⟩ := laws.rows.2.1 (back (some row)) at_ row back2 hmut2 X
  obtain ⟨hc1, hr1⟩ := laws.rows.2.1 s1.rows at_ row back hmut row
  have hobsX := TcpLayerTopDataTakePredicted.obs_rows mem s1 at_ row X (back2 (some X)) rows2 (hcA.trans hc1)
    (by rw [hrA at_]; simp)
    (fun j hj => by rw [hrA j, hr1 j]; simp [hj])
    hcnt2 hrow2 hother2
    (fun h => hq.reports_owed_sound (by rw [← hs1rep]; exact h) at_ row hslot0)
    (fun h => hq.advice_owed_sound (by rw [← hs1adv]; exact h) at_ row hslot0)
  have hs3e := TcpLayerFlow.afterPredicted_flows hs3
  rw [hs3e, hsg']
  cases hp : X.reports.pending <;>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hobsX ⊢ <;>
    exact hobsX

#print axioms ack_state_rev_finish

end TcpLayerTopDataTakePredictedStateAck
