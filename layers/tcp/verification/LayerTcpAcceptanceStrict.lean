import RfcAcceptance
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import LayerTcpAcceptance.Discharged
import LayerTcpAcceptance.Top
import LayerTcpAcceptance.ClosedAck

/-! # RFC acceptance: the release theorem of the TCP layer, RECEIVE in full

`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`: from the constructor's
state, with only the storage laws assumed, the translated layer meets `rfc/tcp`
with the host's full call API, in the form that says which names are settled
(`TcpProtoSpec.HostCalls.tcpHostFormStrict`): a RECEIVE on a name the host still
holds is never answered with "connection does not exist". `Tcp::seat` settles no
name, and `Tcp::unseat` those of its place (`SettledFrom`). The statement as it
was, over `tcpHostForm`, is checked in `LayerTcpAcceptanceDischarged.lean`. A
host that refuses such a RECEIVE is refused on the log by
`RfcFormTcpReceiveRefusedWitness.lean`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

set_option quotPrecheck false in
/-- The form the refutation reads: the host of `topConfig` on a device of
IP MTU 0, keyed with 32 zero octets, with no cookie key, as the release
theorem states it. -/
local notation "topForm" =>
  TcpProtoSpec.HostCalls.tcpHostFormStrict topConfig.receive_bytes 0#u32 (Std.Array.repeat 32#usize 0#u8)
    ((none : Option (Std.Array U8 32#usize)).map TcpLayerCookieTag.keyTag) (fun _ _ => False)

/-- Non-vacuity witness: the TCP layer on `net`'s borrowed storage
(`BorrowTcp`, `&mut [T]`), with the limits of `net`'s crate example, one row
on its own buffers, no cookie key, on a device of IP MTU 1500, meets every
hypothesis of the release theorem, from the host its constructor answers. -/
theorem borrow_meets_rfc_strict :
    type_of% (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := none) borrowMem
      borrow_buf_lawful borrow_runs_lawful borrow_rows_lawful borrow_owed_lawful
      borrowConfig borrowArenas borrowKey borrowHost borrow_new borrowHost rfl
      1500#u32 { borrowHost with device_mtu := 1500#u32 } rfl (Or.inr ⟨by decide, by decide⟩)) :=
  TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := none) borrowMem
    borrow_buf_lawful borrow_runs_lawful borrow_rows_lawful borrow_owed_lawful
    borrowConfig borrowArenas borrowKey borrowHost borrow_new borrowHost rfl
    1500#u32 { borrowHost with device_mtu := 1500#u32 } rfl (Or.inr ⟨by decide, by decide⟩)

#print axioms borrow_meets_rfc_strict

#rfc_acceptance TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (conn.Conn (Slice U8) (Slice assemble.Run)),
    Slice Owed, none, borrowMem, borrow_buf_lawful, borrow_runs_lawful, borrow_rows_lawful,
    borrow_owed_lawful, borrowConfig, borrowArenas, borrowKey, borrowHost, borrow_new, borrowHost, rfl,
    1500#u32, { borrowHost with device_mtu := 1500#u32 }, rfl, Or.inr ⟨by decide, by decide⟩, trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple :=
    fun {M Bf Rn Rw Ow} mem =>
      { Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem with
        arrive := fun self _ _ => ok (.Done, self) })
  (refutes := fun claim => by
    obtain ⟨Rel, hRel0, meets, -⟩ := claim (cookieKey := none) topMem buffer_lawful runs_lawful
      emptyRows_lawful owed_lawful topConfig topArenas (Std.Array.repeat 32#usize 0#u8) topHost top_new
      topHost rfl 0#u32 topHost rfl (Or.inl rfl)
    have hMeets := meets (fun _ _ => False) (fun _ _ _ _ still => still)
    -- Step 1: deliver a valid 20-byte IPv4 ACK in CLOSED; the mutant silently drops it.
    let b1 : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport 6#u8 ackDg)
    obtain ⟨a1, s1, harr1, -, hor1⟩ := hMeets.arrive 0#u64 b1 hRel0 trivial
    rw [Result.ok.injEq, Prod.mk.injEq] at harr1
    obtain ⟨rfl, rfl⟩ := harr1
    rcases hor1 with ⟨es1, hRel1, hat1, hon1, -, -⟩ | ⟨-, hOwes, -⟩
    swap
    · rcases hOwes with ⟨hd, s', hp⟩ | ⟨s₁, hub, hd, s', hp⟩
      · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hp
        rw [topHost_prepare_none] at hp
        simp at hp
      · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked topMem topHost = _ at hub
        rw [topHost_unblocked, Result.ok.injEq] at hub
        subst hub
        change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hp
        rw [topHost_prepare_none] at hp
        simp at hp
    have hRel1 := hRel1 (by intro c; cases c)
    -- Step 2: `prepare` on the unchanged empty host returns `none`, forcing `Finished`.
    obtain ⟨o2, s2, es2, hprep2, hRel2, hat2, -, hnone2⟩ := hMeets.prepare 0#u64 hRel1
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hprep2
    rw [topHost_prepare_none] at hprep2
    rw [Result.ok.injEq, Prod.mk.injEq] at hprep2
    obtain ⟨rfl, rfl⟩ := hprep2
    simp only [List.nil_append] at hat2 hnone2 hRel2
    have hrec0 : (topForm).Recoverable [] 0 :=
      TcpProtoSpec.HostCalls.recoverable_of_hostFinished TcpProtoSpec.HostForm.form_finished_nil rfl rfl List.Pairwise.nil
        (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ h => by cases h) TcpProtoSpec.HostCalls.hostReceiveRefusedOk_nil 0
    have hclk0 : (topForm).clock [] 0#u64 = 0 := rfl
    have hrec1 : (topForm).Recoverable es1 0 := by
      rw [hclk0] at hon1
      simpa using hon1 hrec0
    have hlat_of_at : ∀ l : List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage),
        (topForm).At 0 l →
        (topForm).latest l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [Machines.Rfc.latest]
        have hx0 : ((topForm).time x).getD 0 = 0 := by
          cases ht : (topForm).time x with
          | none => rfl
          | some t => rw [hl x List.mem_cons_self t ht]; rfl
        rw [hx0, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        rfl
    have hlat1 : (topForm).latest es1 = 0 := by
      rw [hclk0] at hat1
      exact hlat_of_at es1 hat1
    have hclk1 : (topForm).clock es1 0#u64 = 0 := by
      unfold Machines.Rfc.clock; rw [hlat1]; rfl
    have hlat2 : (topForm).latest (es1 ++ es2) = 0 := by
      rw [hclk0] at hat1
      rw [hclk1] at hat2
      exact hlat_of_at (es1 ++ es2) (fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1 e h1
        · exact hat2 e h2)
    obtain ⟨hon2, hpull2⟩ := hnone2 trivial
    rw [hclk1] at hon2
    have hrec2_1 := hon2 hrec1
    have hrec2_0 := Machines.Rfc.Recoverable.mono hrec2_1
      (t := (topForm).latest (es1 ++ es2))
      (by rw [hlat2]; omega)
    have hfin := (hpull2 ⟨topHost, topHost_pull_nothing⟩).2 seq.FAR topHost_wake_far
      (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) hrec2_0
    -- Extract Kept for `es := es1 ++ es2`.
    have k2 := hMeets.kept hRel2
    have hdown_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
      have kd := k2.down
      simp only [Machines.Calls.answer, Machines.Calls.downs, Machines.Rfc.madeDown,
        TcpProtoSpec.HostCalls.tcpHostFormStrict, TcpProtoSpec.HostCalls.form] at kd
      exact List.forall₂_nil_left_iff.mp kd
    have hab_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
      simpa [Machines.Calls.answer, Machines.Calls.tookAbove, TcpProtoSpec.HostCalls.tcpHostFormStrict, TcpProtoSpec.HostCalls.form] using k2.above
    have hbel_one : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.below =
        [closedAckBelow] := by
      have kb := k2.below
      simp only [List.nil_append, Machines.Calls.answer, Machines.Calls.tookBelow,
        List.append_nil, b1, TcpProtoSpec.HostCalls.tcpHostFormStrict, TcpProtoSpec.HostCalls.form] at kb
      rw [kb]
      simp only [TcpProtoSpec.HostCalls.tcpReading, ackDg, sl_val]
      rfl
    exact closed_ack_not_finished (es1 ++ es2) hdown_nil hab_nil hbel_one
      (by
        rw [hclk0] at hat1
        rw [hclk1] at hat2
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1 e h1
        · exact hat2 e h2)
      hfin)
  (pin := 13947730281587245733)

end TcpLayerAcceptance

/-! The shape of the release theorem (`#stack_shape`), with Check B2 witness
`borrow_starts`: refused. The start state is built by three answers
(`Tcp::new`, the cookie key's installation, `Tcp::set_device_mtu`), the
device MTU's range is a hypothesis of its own, and the conclusion holds for
every lasting choice of settled names (`Lasting`) and carries the `Tcp::seat`
and `Tcp::unseat` clauses besides `MeetsRfc`. `#guard_msgs` fails this file if
the shape report changes. -/

/--
error: #stack_shape TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged refused:
B1 (hypotheses): 2 hypotheses are constructor answers; the start state is built by one
B1 (hypotheses): installed names [cookieKey, mem, s₀, s₁] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: cookieKey.elim (s₁ = s₀) fun k => Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁
B1 (hypotheses): onDevice names [mem, s₁, deviceMtu, s₂] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂
B1 (hypotheses): range names [deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: deviceMtu = 0#u32 ∨ 68 ≤ ↑deviceMtu ∧ ↑deviceMtu ≤ 65535
C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of [Machines.Calls.MeetsRfc, Machines.Calls.StackMeetsRfc]: it is written by hand, with 6 antecedents of its own
   antecedent: TcpProtoSpec.HostCalls.Lasting settled
   antecedent: Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst
   antecedent: ∃ lay, memory.layout config = ok lay ∧ memory.row_fits mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.corec …
-/
#guard_msgs in
#stack_shape TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged
  (starts := TcpLayerAcceptance.borrow_starts)
