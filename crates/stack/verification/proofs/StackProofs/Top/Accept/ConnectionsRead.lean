import StackProofs.Acceptance.WholeStack
import TcpLayer.Top.Calls.TakesFirst

/-! # The whole-stack statement, `RecordsHold.read`: every connection on TCP's record can be read with the option values the
host takes, the first of each -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin
open Aeneas.Std fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace StackAccept

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {o : Offsets} {s : Settings} {r : Records} {t : Tcp M Bf Rn Rw Ow}

theorem connections_read (rel : TcpTop.TcpRel mem laws s.tcp s.tcpKey s.cookieKey s.mtu t r.tcpLog r.tcpEvents)
    (host : tcpHost o (s.after r.tcpLog) = tcpNamedConfigOf (s.tcp.after r.tcpLog).receive_bytes s.mtu)
    (cookie : s.cookieKey.map o.cookie = tcpCookieTags s.cookieKey) (first : ∀ v vs, o.option (v :: vs) = v)
    (nm) (named : tcpNameId nm ∈ names (toHostLog (project r.tcpLog))) : ConnectionNow o s r nm fun _ _ => True := by
  obtain ⟨cs, reads, took⟩ := TcpTop.reading_takes_first rel o.option first
  rw [← host, ← cookie] at reads
  have own := reads.1 _ named
  obtain ⟨c, rest, is, -⟩ := own.1
  have now := Uniq.current_last (cs _) _ (by rw [is]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil c rest))
  rw [← own.2.2.2.2.2.1, List.length_map] at now
  exact ⟨cs, _, _, named, reads, now, fun syn rest syns =>
    (took _ named _ _ now syn rest syns).imp_right fun taken some_ => .inl (taken some_), trivial⟩

end StackAccept

#print axioms StackAccept.connections_read
