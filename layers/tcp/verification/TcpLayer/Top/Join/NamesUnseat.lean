import TcpLayer.Lemmas.Seat.UnseatKeeps
import TcpLayer.Top.Join.NamesSeat
import TcpLayer.Top.Join.StrictForm

/-! # Unseating a row settles its names

`withNames_unseat`: `Tcp::unseat` keeps the host's invariant, and the names of the emptied place
count as settled from there. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {settled : Nat → Nat → Prop}

theorem withNames_unseat
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    (lasting : Lasting settled) {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {o : Option (conn.Conn Bf Rn)}
    (rel : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h)
    (run : Tcp.unseat mem s at_ = ok (o, s')) :
    let r := tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      (SettledFrom settled l at_)
    ∃ es, WithNames mem (SettledFrom settled l at_)
        (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s' (l ++ es) h ∧
      r.At (r.latest l) es ∧ OnTime r l es (r.latest l) (r.latest l) := by
  obtain ⟨es, after, atTime, onTime⟩ := TcpLayerSeat.unseat_keeps places rel.1 run
  have opened : Opened (l ++ es) :=
    rel.2.opened.of_quiet (xs := []) rel.1.kept (by rw [List.append_nil]; exact after.toRel)
      (fun _ asked => by cases asked) atTime
  have names := rel.2.of_cleared lasting rel.1.kept after.kept (cleared_of_unseat laws places run) opened
  refine ⟨es, ⟨after, names⟩, ?_, ?_⟩
  · rw [strict_latest]; exact atTime
  · rw [strict_latest]; exact onTime_strict names.refused onTime

#print axioms withNames_unseat

end TcpLayerTopJoin
