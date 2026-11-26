import TcpLayerTopCloseArriveUntaken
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
    (step : ∀ proto dg src dst net bytes sy ce base effective,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after (l ++ es) (h ++ [.below b]) ∧
        (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
        OnTime (tcpHostForm config.receive_bytes key) l es
          ((tcpHostForm config.receive_bytes key).clock l now)
          ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨i, row, target, _⟩ := phase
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
      step proto dg src dst net bytes sy true s now rfl addr network datagram syns ce ⟨rfl, rfl⟩
    exact done ce (by simpa only [Tcp.take_with_ce, ↓reduceIte] using take) post atTime onTime
  · obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base (if now > s.clock then now else s.clock)
        rfl addr network datagram syns ce ⟨baseObs, rfl⟩
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    exact done ce (by simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (tcpTopRel_of_obsEq obs post) atTime onTime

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
