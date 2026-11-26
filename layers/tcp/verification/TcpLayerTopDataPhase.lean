import TcpLayerTopCloseArriveUntaken
import TcpLayerTopDataArrivePrep
import TcpLayerTopDataTakeFast
import TcpLayerTopDataRecv
import TcpLayerTopDataSend

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerTopDataPhase

/-- A consumed general take yields the public arrival on either native
transport route. The folded route preserves the general result's row
observations, including the relation after its event suffix. -/
theorem arrive_data_of_general_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase2Arrival mem s b)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      TcpTopRel mem laws config key base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row false → IsOpenDataState row.state →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨at_, row, target, state⟩ := phase
  obtain ⟨proto, dg, src, dst, net, bytes, sy, rfl, addr, network, datagram, syns, route⟩ :=
    TcpLayerTopDataTakeFast.generalTake_of_targetsRow rel now target
  have done : ∀ {i ce after es}, ce_of net dg = ok ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hat htime
    have harr := TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce
      mem s after now proto dg addr network datagram syns hce ht
    exact ⟨.Done, after, harr, trivial,
      Or.inl ⟨es, hrel, hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  rcases route with ce | ⟨ce, base, baseObs, fold⟩
  · obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy true s now at_ row rfl addr network datagram syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simp only [↓reduceIte, List.append_nil]) target state
    exact done ce (by simpa only [Tcp.take_with_ce, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime)
  · let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if now > s.clock then now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    have baseRel : TcpTopRel mem laws config key base (l ++ clockEvents) h :=
      tcpTopRel_of_obsEq baseObs (by simpa only [List.append_nil] using clockRel)
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row false := by
      have sameRows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
        split <;> rfl
      have sameCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s base n _ _ sameCount sameRow _ hfind
      · simpa only [SlotSome, sameCount, sameRow] using hslot
    have effectiveTime : effective.val = t := by
      change effective.val = max now.val (r.latest l)
      rw [← rel.clock_inv.clock_eq]
      unfold effective
      split
      · rename_i earlier
        have h : s.clock.val < now.val := earlier
        omega
      · rename_i later
        have h : ¬ s.clock.val < now.val := later
        omega
    have baseClock : r.clock (l ++ clockEvents) effective = t := by
      have latestClock : r.latest (l ++ clockEvents) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max effective.val (r.latest (l ++ clockEvents)) = t
      rw [effectiveTime, latestClock, Nat.max_self]
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base effective at_ row
        rfl addr network datagram syns ce ⟨baseObs, rfl⟩ baseRel baseClock baseTarget state
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    refine done (es := clockEvents ++ es) ce
      (by simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        tcpTopRel_of_obsEq obs post) ?_ ?_
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

/-- Assemble the data phase from its arrival proof and the native host calls. -/
theorem phase_two_data {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (arrive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      IsPhase2Arrival mem s b → ArriveObl mem laws config key s l h now b) :
    Phase2Data mem laws config key where
  arrive_data := arrive
  call_send := TcpLayerTopDataSend.call_send
  call_receive := TcpLayerTopDataRecv.call_receive

#print axioms arrive_data_of_general_step
#print axioms phase_two_data

end TcpLayerTopDataPhase
