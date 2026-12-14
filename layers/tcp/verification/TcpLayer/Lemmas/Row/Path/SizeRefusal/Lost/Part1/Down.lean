import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.UnsentResetRel

/-! # The segment a size refusal answers, read as the layer's request

The chosen row's segment, as the emission writes it (`emit_row_exec_spec`,
`emit_row_wire_spec`), is the request `prepare` handed down (`hd`): a size
refusal logged as `pathLimited … tx more lost` reads the layer's events
`[.down (.request hd.requested), .unsent (.TooLarge limit)]` as that segment
going down, whatever its time, limit or `lost`. The send's local reading
(`Tx.loc`) is the caller's (`locOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}

/-- The chosen row's segment, at the prepare's clock, read as the request
`prepare` handed down. -/
theorem size_refusal_down
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (pair : Lookup.Pair AddressesRoutes.Address) (hpair_eq : endsToPair row.ends = pair)
    (limit : U32) (nm t L : Nat) (lost : Bool) (locOf : Segment → SendLocal) :
    ∃ (tx : Tx) (more : SendMore), tx.t = s'.clock.val ∧ tx.loc = locOf tx.seg ∧
      more = TcpLayerTopTimersRowEmit.rowSendMore row pair ∧
      List.Forall₂ tcpReading.down
        (downs ([.down (.request hd.requested), .unsent (.TooLarge limit)] : List LayerEv))
        ([CallsEv.pathLimited nm pair t L tx more lost].flatMap
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).down) := by
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, _, _, _, _, _, tos, _, hsend, htos_div, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr_at⟩ := hslot
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨_, out', row1, _, _, hout'_len, hslot1, _, _, _, hwr, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
  have ⟨_, _, _, hr1_at⟩ := hslot1
  have hrow1_eq : row1 = row := Option.some.inj (ok_inj (hr1_at.symm.trans hr_at))
  subst row1
  obtain ⟨seg, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec now hd at_ row pair out0 out' rel prep
      selected rel' hslot hpair_eq hout'_len hwr
  let more := TcpLayerTopTimersRowEmit.rowSendMore row pair
  let tx : Tx :=
    { t := s'.clock.val
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := locOf seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  refine ⟨tx, more, rfl, rfl, rfl, ?_⟩
  change List.Forall₂ _ _ [Down.conn pair.localSocket.address pair.remoteSocket.address
    (.segment tx.bytes tx.ect tx.dontFragment more)]
  simp only [downs, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown]
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  have hbh := TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row s'.built.plan s'.built
    ready0.cold_tx_sound ready0.tx_ok ready0.built_ok
  have hlen_le4 : hd.len.val ≤ 4294967295 := by
    have := ready0.len_eq; have := hbh.1; have := hbh.2.2.1; omega
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields
      ⟨row.ends, 0#u32, 0#u32, 0#u8, 0#u16, tos, row.settings.hop_limit, false, 0#u32, 0#u32⟩
      hd.len hlen_le4 hd.requested hsend
  simp only [tcpReading]
  refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
  · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
  · exact hrq_df
  · rw [hrq_tos, htos_div]; rfl
  · intro v hv
    have hv' : row.settings.hop_limit = some v := hrq_hop.symm.trans hv
    simp only [more, TcpLayerTopTimersRowEmit.rowSendMore, hv']
  · rw [hrq_pay, ← hout'_len]; simp [tx, tcpOcts]

end TcpLayerSizeRefusal
