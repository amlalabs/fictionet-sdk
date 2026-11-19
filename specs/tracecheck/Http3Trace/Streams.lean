import QuicTrace.Relation

namespace Http3Trace

structure Fragment where
  fromServer : Bool
  id : Nat
  offset : Nat
  data : QuicSpec.Bytes
  fin : Bool

def fragments (packets : List QuicTrace.PacketView) : List Fragment :=
  packets.flatMap fun p => p.frameList.filterMap fun
    | .stream id off data fin => some ⟨p.fromServer, id, off, data, fin⟩
    | _ => none

structure Stream where
  fromServer : Bool
  id : Nat
  data : QuicSpec.Bytes := []
  finalSize : Option Nat := none
deriving Repr

/-- The ordered slices must cover a prefix without holes. Overlaps must
agree, and all FINs must specify the same final size. -/
def Stream.append (s : Stream) (fragment : Fragment) : Option Stream := do
  let stop := fragment.offset + fragment.data.length
  let overlap := s.data.length - fragment.offset
  let size := max s.data.length stop
  if fragment.offset > s.data.length ||
      (s.data.drop fragment.offset).take fragment.data.length != fragment.data.take overlap then
    none
  else
    let final := if fragment.fin then some stop else s.finalSize
    if s.finalSize.any (fun existing => final != some existing) ||
        final.any (fun existing => size > existing) then
      none
    else
      some { s with data := s.data ++ fragment.data.drop overlap, finalSize := final }

def assemble (packets : List QuicTrace.PacketView) : Option (List Stream) :=
  let pieces := fragments packets
  let streams := (pieces.map (fun f => (f.fromServer, f.id))).eraseDups
  streams.mapM fun (server, id) =>
    let chunks := pieces.filter (fun f => f.fromServer == server && f.id == id)
    (chunks.mergeSort (fun a b => a.offset ≤ b.offset)).foldlM Stream.append ⟨server, id, [], none⟩

end Http3Trace
