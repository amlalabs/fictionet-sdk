import StackProofs.Top.Glue.PollUdpRetainedBundleRecovery
import UdpLayer.Step.Arrive

/-! Native incoming datagrams and ICMP reports on `RetainedUdpBundleState`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedArrive

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsArr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem find_loop_lt {mem : memory.Memory UM U P Rows Addr} {r : Rows}
    {port : U16} {sp : Option fictionet_core.addresses.Address}
    {src : fictionet_core.addresses.Address} {sport : U16} {n : Usize} :
    ∀ (k : Nat) (at_ res : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_loop mem r port sp src sport n at_ = ok (some res) → res.val < n.val := by
  intro k
  induction k with
  | zero =>
    intro at_ res hk hle hRun
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_loop] at hRun; simp [hge] at hRun
  | succ k ih =>
    intro at_ res hk hle hRun
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_loop] at hRun; simp only [hlt, ↓reduceIte] at hRun
    obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hRun
    cases o with
    | none =>
      simp only [hat1, bind_ok] at h1
      exact ih at1 res (by omega) (by omega) h1
    | some sk =>
      obtain ⟨b1, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨b2, _, h3⟩ := Library.bind_ok_inv h2
      by_cases hit : ((((sk.port = port) && (port != 0#u16)) && b1) && b2) = true
      · simp only [hit, ↓reduceIte, ok.injEq, Option.some.injEq] at h3; subst res; exact hltv
      · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok] at h3
        exact ih at1 res (by omega) (by omega) h3

private theorem find_acquiring_loop_lt {mem : memory.Memory UM U P Rows Addr} {r : Rows}
    {port : U16} {n : Usize} :
    ∀ (k : Nat) (at_ res : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_acquiring_loop mem r port n at_ = ok (some res) → res.val < n.val := by
  intro k
  induction k with
  | zero =>
    intro at_ res hk hle hRun
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_acquiring_loop] at hRun; simp [hge] at hRun
  | succ k ih =>
    intro at_ res hk hle hRun
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_acquiring_loop] at hRun; simp only [hlt, ↓reduceIte] at hRun
    obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hRun
    cases o with
    | none =>
      simp only [hat1, bind_ok] at h1
      exact ih at1 res (by omega) (by omega) h1
    | some sk =>
      cases boot : sk.bootstrap with
      | Off =>
          simp only [boot, bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1] at h1
          exact ih at1 res (by omega) (by omega) h1
      | Acquiring =>
          simp only [boot, bind_ok, Bool.and_true] at h1
          by_cases hit : (decide (sk.port = port) && port != 0#u16) = true
          · simp only [hit, ↓reduceIte, ok.injEq, Option.some.injEq] at h1
            subst res
            exact hltv
          · simp only [hit, hat1, bind_ok] at h1
            exact ih at1 res (by omega) (by omega) h1

private theorem sender_loop_lt {mem : memory.Memory UM U P Rows Addr} {r : Rows}
    {port : U16} {src dst : fictionet_core.addresses.Address} {dport : U16} {n : Usize} :
    ∀ (k : Nat) (at_ res : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.sender_loop mem r port src dst dport n at_ = ok (some res) → res.val < n.val := by
  intro k
  induction k with
  | zero =>
    intro at_ res hk hle hRun
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.sender_loop] at hRun; simp [hge] at hRun
  | succ k ih =>
    intro at_ res hk hle hRun
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.sender_loop] at hRun; simp only [hlt, ↓reduceIte] at hRun
    obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hRun
    cases o with
    | none =>
      simp only [hat1, bind_ok] at h1
      exact ih at1 res (by omega) (by omega) h1
    | some sk =>
      obtain ⟨b1, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨b2, _, h3⟩ := Library.bind_ok_inv h2
      by_cases hit : ((((sk.port = port) && (port != 0#u16)) && b1) && b2) = true
      · simp only [hit, ↓reduceIte, ok.injEq, Option.some.injEq] at h3; subst res; exact hltv
      · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok] at h3
        exact ih at1 res (by omega) (by omega) h3

private theorem queue_arrival_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsArr mem)) {n at_ : Usize} {s : UdpState} {r0 : Rows} {s0' : UdpState}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {sp : U16} {requestedSource : Option fictionet_core.addresses.Address}
    (hSame : SameNonTxRows mem n s.rows r0) (hLt : at_.val < n.val)
    (hRun : UdpEffect.QueueArrivalRun mem { s with rows := r0 } at_ d octets p sp requestedSource s0') :
    ∃ s', Udp.queue_arrival mem s at_ d octets p sp requestedSource = ok s' ∧
      SameNonTxRows mem n s'.rows s0'.rows ∧
      SameSendQueues mem s.rows s'.rows ∧
      s'.source4 = s0'.source4 ∧ s'.source6 = s0'.source6 ∧
      s'.size4_max = s0'.size4_max ∧ s'.size6_max = s0'.size6_max ∧
      s'.addresses = s0'.addresses ∧ s'.send_error = s0'.send_error ∧
      s'.send_error_at = s0'.send_error_at ∧ s'.bootstrap = s0'.bootstrap ∧
      s'.ephemeral_key = s0'.ephemeral_key ∧ s'.ephemeral_binds = s0'.ephemeral_binds := by
  cases hRun with
  | empty prep hrm0 =>
    obtain ⟨o0, back0, acc0⟩ := rows.law.agree r0 at_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (acc0.row_mut.symm.trans hrm0))
    have hN1 := (hSame.none_iff at_ hLt).mpr acc0.row
    obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows at_
    rw [acc1.row] at hN1; obtain rfl := Library.ok_inj hN1
    have hEq0 := rows.none_back r0 at_ back0 acc0.row_mut
    have hEq1 := rows.none_back s.rows at_ back1 acc1.row_mut
    refine ⟨{ s with rows := back1 none }, UdpEffect.queue_arrival_of_run (.empty prep acc1.row_mut),
      by rw [hEq1, hEq0]; exact hSame,
      by rw [hEq1]; exact SameSendQueues.refl rows s.rows,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | queued prep hrm0 push0 =>
    rename_i options chk s2 back0 b qRx
    obtain ⟨o0, back0', acc0⟩ := rows.law.agree r0 at_
    obtain ⟨hSome, rfl⟩ := Prod.mk.inj (Library.ok_inj (acc0.row_mut.symm.trans hrm0))
    obtain rfl := hSome
    obtain ⟨s1, h1, hEq⟩ := hSame.row_some_of_right rows hLt acc0.row
    obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows at_
    obtain rfl := Library.ok_inj (acc1.row.symm.trans h1)
    cases push0 with
    | mk hsl hpu =>
      rename_i payload
      have hpu1 : UdpEffect.QueuePushPartsRun mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1.rx
          (UdpBuild.queueMeta p.2 p.1 sp 0#usize 0#usize (.Datagram requestedSource chk (Slice.len options)))
          options payload b qRx := by
        rw [hEq.rx]; exact hpu
      have hRun1 := UdpEffect.queue_arrival_of_run (.queued prep acc1.row_mut (.mk hsl hpu1))
      have hw0 := rows.law.write r0 at_ s2 back0' acc0.row_mut { s2 with rx := qRx }
      have hw1 := rows.law.write s.rows at_ s1 back1 acc1.row_mut { s1 with rx := qRx }
      have hSame' : SameNonTxRows mem n (back1 (some { s1 with rx := qRx })) (back0' (some { s2 with rx := qRx })) :=
        ⟨hw1.count.trans hSame.count1, hw0.count.trans hSame.count2,
         fun j hj => by
           rw [hw1.rows j, hw0.rows j]
           by_cases he : j = at_
           · subst he; simp
           · rw [ite_eq_right he, ite_eq_right he]; exact hSame.none_iff j hj,
         fun j sa sb hj ha hb => by
           rw [hw1.rows j] at ha; rw [hw0.rows j] at hb
           by_cases he : j = at_
           · subst he; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb
             subst sa; subst sb
             exact ⟨hEq.port, hEq.address, hEq.remote, rfl, hEq.deferred, hEq.bootstrap,
               hEq.wait_v6, hEq.checked4, hEq.checked6⟩
           · rw [ite_eq_right he] at ha; rw [ite_eq_right he] at hb
             exact hSame.some_eq j sa sb hj ha hb⟩
      exact ⟨{ s with rows := back1 (some { s1 with rx := qRx }) }, hRun1, hSame',
        SameSendQueues.write rows acc1.row acc1.row_mut rfl rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def reportSelection {memoryMemoryInst : memory.Memory UM U P Rows Addr}
    (self : UdpState)
    (source destination : addresses.Address) (src_port dst_port : U16)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (de de1 : fictionet_interface_datagrams.DatagramEndpoints)
    (header bytes original quoted : Slice U8) (im : fictionet_interface_datagrams.IcmpMessage) :
    Result UdpEffect.TakeArrival := do
  let o ←
    Udp.sender memoryMemoryInst self src_port source destination
      dst_port
  match o with
  | none => ok fictionet_core.layer.Arrival.Done
  | some «at» =>
    let o1 ←
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        self.rows «at»
    match o1 with
    | none => ok fictionet_core.layer.Arrival.Done
    | some s =>
      let a ←
        fictionet_interface_datagrams.ErroredSharedASliceU8.source
          { e with control_endpoints := de, quoted_endpoints := de1
          }
      let a1 ←
        fictionet_interface_datagrams.ErroredSharedASliceU8.destination
          { e with control_endpoints := de, quoted_endpoints := de1
          }
      let o2 ←
        fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination
          { e with control_endpoints := de, quoted_endpoints := de1
          }
      let rp ←
        Socket.receive_port
          memoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
          memoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
          memoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst
          s
      ok (fictionet_core.layer.Arrival.Up
        (fictionet_interface_datagrams_with_ports.FromUdp.Icmp
        «at» rp
        {
          control :=
            {
              source := a,
              destination := a1,
              hop_limit := e.hop_limit,
              fragment_header := e.fragment_header,
              header,
              spec_dest := o2,
              bytes
            },
          protocol := e.protocol,
          original_header := original,
          quoted,
          message := im
        }))

private theorem reportSelection_sameNonTx {memoryMemoryInst : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsArr memoryMemoryInst)) {n : Usize} {self : UdpState} {r0 : Rows}
    (sameRows : SameNonTxRows memoryMemoryInst n self.rows r0)
    (source destination : addresses.Address) (src_port dst_port : U16)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (de de1 : fictionet_interface_datagrams.DatagramEndpoints)
    (header bytes original quoted : Slice U8) (im : fictionet_interface_datagrams.IcmpMessage) :
    reportSelection (memoryMemoryInst := memoryMemoryInst) self
        source destination src_port dst_port e de de1 header bytes original quoted im =
      reportSelection (memoryMemoryInst := memoryMemoryInst) { self with rows := r0 }
        source destination src_port dst_port e de de1 header bytes original quoted im := by
  have senderSame :
      Udp.sender memoryMemoryInst self src_port source destination dst_port =
        Udp.sender memoryMemoryInst { self with rows := r0 } src_port source destination dst_port := by
    unfold Udp.sender
    rw [sameRows.count1, sameRows.count2, bind_ok, bind_ok]
    exact sender_loop_sameNonTx rows sameRows src_port source destination dst_port
      n.val 0#usize (by simp) (by scalar_tac)
  obtain ⟨slot, sender, found⟩ := sender_spec (X := UM) memoryMemoryInst { self with rows := r0 }
    src_port source destination dst_port n sameRows.count2 (fun i => by
      obtain ⟨row, _, access⟩ := rows.law.agree r0 i
      exact ⟨row, access.row⟩)
  unfold reportSelection
  simp only [senderSame.trans sender, sender, bind_ok]
  cases slot with
  | none => rfl
  | some i =>
    have bound := found.1
    obtain ⟨row, _, access⟩ := rows.law.agree self.rows i
    cases row with
    | none =>
      have read := (sameRows.none_iff i bound).mp access.row
      simp only [access.row, read, bind_ok]
    | some sock =>
      obtain ⟨_, read, matchRow⟩ := sameRows.row_some_of_left rows bound access.row
      simp only [access.row, read, bind_ok, matchRow.receive_port_eq]

private def reportWithSelection
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (own : addresses.Address → Result Bool)
    (select : addresses.Address → addresses.Address → U16 → U16 →
      fictionet_interface_datagrams.Errored (Slice U8) →
      fictionet_interface_datagrams.DatagramEndpoints → fictionet_interface_datagrams.DatagramEndpoints →
      Slice U8 → Slice U8 → Slice U8 → Slice U8 →
      fictionet_interface_datagrams.IcmpMessage → Result UdpEffect.TakeArrival) :
    Result UdpEffect.TakeArrival := do
  if e.protocol != PROTOCOL
  then ok fictionet_core.layer.Arrival.Done
  else
    let header ← fictionet_interface_datagrams.ErroredSharedASliceU8.header e
    let bytes ← fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e
    let original ←
      fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e
    let quoted ← fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e
    let (de, v4) ←
      match e.control_endpoints with
      | fictionet_interface_datagrams.DatagramEndpoints.V4 _ _ =>
        ok (e.control_endpoints, true)
      | fictionet_interface_datagrams.DatagramEndpoints.V6 _ _ =>
        ok (e.control_endpoints, false)
    let (de1, b) ←
      match e.quoted_endpoints with
      | fictionet_interface_datagrams.DatagramEndpoints.V4 _ _ =>
        ok (e.quoted_endpoints, true)
      | fictionet_interface_datagrams.DatagramEndpoints.V6 _ _ =>
        ok (e.quoted_endpoints, false)
    if v4 != b
    then ok fictionet_core.layer.Arrival.Done
    else
      let im ←
        fictionet_interface_datagrams.ErroredSharedASliceU8.message
          { e with control_endpoints := de, quoted_endpoints := de1 }
      if v4 && (im.kind = 4#u8)
      then ok fictionet_core.layer.Arrival.Done
      else
        let (source, destination) ←
          fictionet_interface_datagrams.DatagramEndpoints.addresses de1
        let b1 ← own source
        if b1
        then
          let i := Slice.len quoted
          if i < 4#usize
          then ok fictionet_core.layer.Arrival.Done
          else
            let b2 ← zero_checksum quoted
            if (¬ v4) && b2
            then ok fictionet_core.layer.Arrival.Done
            else
              let i1 ← Slice.index_usize quoted 0#usize
              let i2 ← lift (core.convert.num.FromU16U8.from i1)
              let i3 ← i2 <<< 8#i32
              let i4 ← Slice.index_usize quoted 1#usize
              let i5 ← lift (core.convert.num.FromU16U8.from i4)
              let src_port ← lift (i3 ||| i5)
              let i6 ← Slice.index_usize quoted 2#usize
              let i7 ← lift (core.convert.num.FromU16U8.from i6)
              let i8 ← i7 <<< 8#i32
              let i9 ← Slice.index_usize quoted 3#usize
              let i10 ← lift (core.convert.num.FromU16U8.from i9)
              let dst_port ← lift (i8 ||| i10)
              select source destination src_port dst_port e de de1 header bytes original quoted im
        else ok fictionet_core.layer.Arrival.Done

private theorem report_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsArr mem)) {n : Usize} {s : UdpState} {r0 : Rows}
    (hSame : SameNonTxRows mem n s.rows r0)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.report mem s e = Udp.report mem { s with rows := r0 } e := by
  let shadow : UdpState := { s with rows := r0 }
  have ownSame : Udp.own mem s = Udp.own mem shadow := rfl
  have selectionSame : reportSelection (memoryMemoryInst := mem) s =
      reportSelection (memoryMemoryInst := mem) shadow := by
    funext src dst sport dport error control quote header bytes original quoted message
    exact reportSelection_sameNonTx rows hSame src dst sport dport error control quote
      header bytes original quoted message
  change reportWithSelection e (Udp.own mem s) (reportSelection (memoryMemoryInst := mem) s) =
    reportWithSelection e (Udp.own mem shadow) (reportSelection (memoryMemoryInst := mem) shadow)
  rw [ownSame, selectionSame]

private theorem find_acquiring_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsArr mem)) {n : Usize} {s : UdpState} {r0 : Rows}
    (sameRows : SameNonTxRows mem n s.rows r0) (port : U16) :
    Udp.find_acquiring mem s port = Udp.find_acquiring mem { s with rows := r0 } port := by
  unfold Udp.find_acquiring
  rw [sameRows.count1, sameRows.count2, bind_ok, bind_ok]
  have loop := find_acquiring_loop_sameNonTx rows sameRows port n.val 0#usize (by simp) (by scalar_tac)
  change (BootstrapMode.acquiring mem s.bootstrap >>= fun active =>
      if active then Udp.find_acquiring_loop mem s.rows port n 0#usize else ok none) =
    (BootstrapMode.acquiring mem s.bootstrap >>= fun active =>
      if active then Udp.find_acquiring_loop mem r0 port n 0#usize else ok none)
  simp only [loop]

private theorem arriveOfEffect {mem : memory.Memory UM U P Rows Addr}
    {s : UdpState} {now : U64} {below : Bl} {out : UdpEffect.TakeArrival × UdpState}
    (run : UdpEffect.ArriveRun mem s below out) :
    (UdpTakes mem).arrive s now below = ok out :=
  UdpEffect.arrive_of_run (now := now) run

private theorem arrive_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsArr mem)) {n : Usize} {s s0' : UdpState} {r0 : Rows}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (hSame : SameNonTxRows mem n s.rows r0)
    (hArr0 : (UdpTakes mem).arrive { s with rows := r0 } now b = ok (a, s0')) :
    ∃ s', (UdpTakes mem).arrive s now b = ok (a, s') ∧
      SameNonTxRows mem n s'.rows s0'.rows ∧
      SameSendQueues mem s.rows s'.rows ∧
      s'.source4 = s0'.source4 ∧ s'.source6 = s0'.source6 ∧
      s'.size4_max = s0'.size4_max ∧ s'.size6_max = s0'.size6_max ∧
      s'.addresses = s0'.addresses ∧ s'.send_error = s0'.send_error ∧
      s'.send_error_at = s0'.send_error_at ∧ s'.bootstrap = s0'.bootstrap ∧
      s'.ephemeral_key = s0'.ephemeral_key ∧ s'.ephemeral_binds = s0'.ephemeral_binds := by
  have hRun := UdpEffect.arrive_to_run (now := now) hArr0
  cases hRun with
  | probe_due =>
    rename_i proto notice
    exact ⟨s, arriveOfEffect (mem := mem) (now := now) (.probe_due (proto := proto) (pn := notice)), hSame, SameSendQueues.refl rows s.rows,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | error hrep hslot =>
    rename_i proto e slot
    rw [← report_sameNonTx rows hSame] at hrep
    exact ⟨{ s with too_big := slot }, arriveOfEffect (mem := mem) (now := now)
      (.error (proto := proto) (e := e) hrep hslot), hSame,
      SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | transport hTake =>
    cases hTake with
    | acquiring_branch hacq hAcq =>
      cases hAcq with
      | bad_header hdec =>
        exact ⟨s, arriveOfEffect (.transport (.acquiring_branch hacq (.bad_header hdec))),
          hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bad_checksum hdec htr hck =>
        exact ⟨s, arriveOfEffect (.transport (.acquiring_branch hacq (.bad_checksum hdec htr hck))),
          hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bad_source hdec htr hck hsi =>
        exact ⟨s, arriveOfEffect (.transport (.acquiring_branch hacq (.bad_source hdec htr hck hsi))),
          hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | unmatched hval hpts hfa =>
        have hfa1 := UdpEffect.find_acquiring_to_run ((find_acquiring_sameNonTx rows hSame _).trans (UdpEffect.find_acquiring_of_run hfa))
        exact ⟨s, arriveOfEffect (.transport (.acquiring_branch hacq (.unmatched hval hpts hfa1))),
          hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | matched hval hpts hfa hq =>
        have hfaOk := UdpEffect.find_acquiring_of_run hfa
        have hfa1 := UdpEffect.find_acquiring_to_run ((find_acquiring_sameNonTx rows hSame _).trans hfaOk)
        have matchedBound {port : U16} {slot : Usize}
            (found : UdpEffect.FindAcquiringRun mem { s with rows := r0 } port (some slot)) :
            slot.val < n.val := by
          have native := UdpEffect.find_acquiring_of_run found
          cases found with
          | on boot count loop =>
            unfold Udp.find_acquiring at native
            simp only [UdpEffect.bootstrap_mode_acquiring_of_run boot, bind_ok, ↓reduceIte,
              hSame.count2] at native
            exact find_acquiring_loop_lt n.val 0#usize slot (by simp) (by scalar_tac) native
        have hLt := matchedBound hfa
        cases hq with
        | mk hspec hqa =>
          obtain ⟨s', hs', hSame', hSQ, hCfg⟩ := queue_arrival_sameNonTx rows hSame hLt hqa
          exact ⟨s', arriveOfEffect (.transport (.acquiring_branch hacq
            (.matched hval hpts hfa1 (.mk hspec (UdpEffect.queue_arrival_to_run hs'))))),
            hSame', hSQ, hCfg⟩
    | bad_header hna hdec =>
      exact ⟨s, arriveOfEffect (.transport (.bad_header hna hdec)),
        hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | bad_checksum hna hdec htr hck =>
      exact ⟨s, arriveOfEffect (.transport (.bad_checksum hna hdec htr hck)),
        hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | bad_source hna hdec htr hch =>
      exact ⟨s, arriveOfEffect (.transport (.bad_source hna hdec htr hch)),
        hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | unmatched_silent hna hval hlk hun =>
      have hEq (port : U16) (specific : Option addresses.Address)
          (src : addresses.Address) (srcPort : U16) :
          Udp.find mem s port specific src srcPort =
            Udp.find mem { s with rows := r0 } port specific src srcPort := by
        unfold Udp.find; rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
        exact find_loop_sameNonTx rows hSame port specific src srcPort n.val 0#usize (by simp) (by scalar_tac)
      have hf1 := UdpEffect.find_to_run ((hEq _ _ _ _).trans (UdpEffect.find_of_run hlk.find_run))
      exact ⟨s, arriveOfEffect (.transport (.unmatched_silent hna hval ⟨hlk.ports, hlk.spec_run, hf1⟩ hun)),
        hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | unmatched_refused hna hval hlk hun =>
      have hEq (port : U16) (specific : Option addresses.Address)
          (src : addresses.Address) (srcPort : U16) :
          Udp.find mem s port specific src srcPort =
            Udp.find mem { s with rows := r0 } port specific src srcPort := by
        unfold Udp.find; rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
        exact find_loop_sameNonTx rows hSame port specific src srcPort n.val 0#usize (by simp) (by scalar_tac)
      have hf1 := UdpEffect.find_to_run ((hEq _ _ _ _).trans (UdpEffect.find_of_run hlk.find_run))
      exact ⟨s, arriveOfEffect (.transport (.unmatched_refused hna hval ⟨hlk.ports, hlk.spec_run, hf1⟩ hun)),
        hSame, SameSendQueues.refl rows s.rows, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | matched hna hval hlk hqa =>
      rename_i slot
      have hfOk := UdpEffect.find_of_run hlk.find_run
      have hEq (port : U16) (specific : Option addresses.Address)
          (src : addresses.Address) (srcPort : U16) :
          Udp.find mem s port specific src srcPort =
            Udp.find mem { s with rows := r0 } port specific src srcPort := by
        unfold Udp.find; rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
        exact find_loop_sameNonTx rows hSame port specific src srcPort n.val 0#usize (by simp) (by scalar_tac)
      have hf1 := UdpEffect.find_to_run ((hEq _ _ _ _).trans hfOk)
      have hLt : slot.val < n.val := by
        unfold Udp.find at hfOk; rw [hSame.count2, bind_ok] at hfOk
        exact find_loop_lt n.val 0#usize slot (by simp) (by scalar_tac) hfOk
      obtain ⟨s', hs', hSame', hSQ, hCfg⟩ := queue_arrival_sameNonTx rows hSame hLt hqa
      exact ⟨s', arriveOfEffect (.transport (.matched hna hval ⟨hlk.ports, hlk.spec_run, hf1⟩
        (UdpEffect.queue_arrival_to_run hs'))), hSame', hSQ, hCfg⟩

private theorem arrive_ev_lift_sending {facts : Udp.Host.Facts} {q q0' : Udp.Host.Run}
    {ev : Udp.Host.Ev Msg} (hAbove : ev.above = [])
    (hFact : ev.Factual facts { q with sending := [] })
    (hStep : Udp.Host.RunStep (Message := Msg) { q with sending := [] } ev q0') :
    ev.Factual facts q ∧
    Udp.Host.RunStep (Message := Msg) q ev { q0' with sending := q.sending } := by
  cases ev with
  | step e r =>
    have hNotSend : ∀ f req, e ≠ .send f req := fun f req h => by subst h; cases hAbove
    have hNotBoot : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False :=
      fun p h _ => by subst h; cases hAbove
    have hFact' : (Udp.Host.Ev.step e r).Factual facts q := by
      cases e with
      | send f req => exact (hNotSend f req rfl).elim
      | arrival _ _ | acquiredArrival _ _ | icmp _ _ _ | query _ _ | bind _ _ _ _ _
      | close _ | receive _ _ | permitBootstrap _ | endBootstrap _ | sendError _
      | probeDue _ => exact hFact
    have hAt := Udp.Host.runStep_step_iff.mp hStep
    exact ⟨hFact', Udp.Host.runStep_step_iff.mpr
      ⟨hAt.send_error_room, hAt.unreachable, hAt.step,
       (Udp.Host.sending_after_eq_self hNotBoot _).symm, hAt.errors, hAt.ephemeral_binds⟩⟩
  | take _ _ _ => cases hAbove
  | send _ _ _ _ => obtain ⟨⟨pre, _, hE, _⟩, _⟩ := hStep; cases pre <;> cases hE
  | failSend _ _ _ _ => obtain ⟨⟨pre, _, hE, _⟩, _⟩ := hStep; cases pre <;> cases hE
  | failEnded _ _ _ _ => obtain ⟨⟨pre, _, hE, _⟩, _⟩ := hStep; cases pre <;> cases hE
  | takeError _ =>
    obtain ⟨h1, h2, _, h4, h5⟩ := hStep
    exact ⟨trivial, h1, h2, rfl, h4, h5⟩
  | deliverError _ =>
    obtain ⟨h1, h2, _, h4⟩ := hStep
    exact ⟨trivial, h1, h2, rfl, h4⟩
  | upperRefusal =>
    rw [hStep]; exact ⟨trivial, rfl⟩

/-- Incoming IP datagram or ICMP notice on `RetainedUdpBundleState` under the
live effective configuration. -/
theorem RetainedUdpBundleState.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsArr mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (b : Bl) (evidence : Udp.Host.udpArrivalEvidence b) :
    ∃ a next q' es,
      (UdpTakes mem).arrive s now b = ok (a, next) ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es) (h ++ .below b :: answer a) q' tagged ∧
      q'.live = q.live := by
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨a, next0, native⟩ :=
    arrive_sim mem metaLaw payload rows st.body.config.cfg_ok sim0 now b fLive
      lfLive.settings lfLive.host_addresses lfLive.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next, hArr, hSame', hSQ, hCfg⟩ := arrive_sameNonTx rows hSame0 native.arrive
  obtain ⟨hFact, hStep⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  let afterRes : Udp.Host.RunWithResolution := { q.res with udp := udp' }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) afterRes :=
    ⟨st.body.agrees, st.body.agrees, hFact, hStep, result.pending _⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev)))) q' from ⟨rfl, hResStep⟩)
  let xs : List UdpPullHistoryItem := .below b :: answer a
  have hKept' := kept_append_retained_base_events (events := [.ordinary ev]) (step := xs) st.kept ⟨q', hRun'⟩
    (by
      have rest : tookBelow udpPullReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change ev.below.map Sum.inl ++ [] = _
      rw [result.below]
      change [Sum.inl (belowOf (.record b))] ++ [] =
        [Sum.inl (Udp.Host.udpReading.below (downs h) (.record b))] ++
          tookBelow udpPullReading (h ++ [.below b]) (answer a)
      rw [rest, udpReading_below_eq])
    (by
      have rest : tookAbove udpPullReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change (ev.above ++ []).map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit) = _
      rw [result.above]
      simp only [xs, tookAbove, rest, List.append_nil]; rfl)
    (by
      have records : ups xs = match (generalizing := false) a with | .Up x => [.record x] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpPullReading.up (ups xs) ((ev.up ++ []).map Sum.inl)
      rw [records, List.append_nil, List.forall₂_map_right_iff]
      have hup := result.up
      generalize hus : ev.up = us at hup ⊢
      cases a with
      | Up x => cases hup with | cons h1 h2 => cases h2; exact .cons ((udpReading_up_iff (.record x) _).2 h1) .nil
      | Done | Held | Refused _ => cases hup; exact .nil)
    (by
      have refusals : downs xs =
          match (generalizing := false) a with | .Refused reason => [.refusal reason] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpPullReading.down (downs xs) (ev.down ++ [])
      rw [refusals, List.append_nil]
      exact result.down.imp (fun x y read => (udpReading_down_iff x y).2 read))
  have sim0' : Sim mem (cfgWithLive c₀ q.live) next0 { udp' with sending := [] }
      (ups (projectUdpHistory (h ++ xs))) n := by
    have hEqU : { udp' with sending := ([] : List Udp.Host.Taken) } = udp0 := by
      cases udp0; dsimp only [udp'] at *; simp only [Udp.Host.Run.mk.injEq, true_and, and_true]
      exact result.sending.symm
    rw [hEqU, projectUdpHistory_append, ups_append]
    cases a <;> exact result.sim
  have body' := st.body.of_nonTxSim rows sim0' hSame' hSQ rfl hCfg
  have hNotUnfit' : next.send_error = none ∨ next.send_error_at ≠ UNFIT := body'.config.send_error
  exact ⟨a, next, q', [.configured (.pull (.base (.ordinary ev)))], hArr, native.not_held, native.hands,
    ⟨hRun', hKept', hNotUnfit', body', st.slotSound.ordinary hResStep result.noDelivery⟩, rfl⟩

/-- Exact `MeetsRfc.arrive` clause for `RetainedUdpBundleRel` over
`retainedUdpForm facts₀ c₀`, `udpPullReading`, and `udpArrivalEvidence`. -/
theorem retainedUdpBundleRel_arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsArr mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (now : U64) (b : Bl) (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    let r := retainedUdpForm facts₀ c₀
    withArrivalEvidence (some Udp.Host.udpArrivalEvidence) b
      (∃ a s', (UdpTakes mem).arrive s now b = ok (a, s') ∧ Hands Udp.Host.udpBack b a ∧
        ((∃ es, (a ≠ .Held → RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen (UdpTakes mem) r (fun _ _ => True)
            (RetainedUdpBundleRel mem c₀ facts₀ n) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
            RetainedUdpBundleRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare (UdpTakes mem) s now ∨ HeldBack (UdpTakes mem) s now) ∧
          r.controlOnly l (udpPullReading.below (downs h) (.record b)) ∧
          ∃ es, RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))) := by
  intro r received
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨a, next, q', es, hArr, notHeld, hands, st', _⟩ :=
    st.arrive metaLaw payload rows lf now b received
  refine ⟨a, next, hArr, hands, Or.inl ⟨es, fun _ => ⟨q', tagged, st'⟩,
    retainedUdpForm_at _ _ _ _, st'.onTime lf.send_facts _ _,
    (fun hH => (notHeld hH).elim), fun x _ why _ => ?_⟩⟩
  have refused := st'.upper_refusal why
  exact ⟨next, [.configured (.pull (.base (.ordinary .upperRefusal)))], rfl,
    ⟨q', tagged, by simpa only [List.append_assoc] using refused⟩,
    retainedUdpForm_at _ _ _ _, refused.onTime lf.send_facts _ _⟩

end RetainedArrive

#print axioms RetainedUdpBundleState.arrive
#print axioms retainedUdpBundleRel_arrive

end StackGlue.Poll
