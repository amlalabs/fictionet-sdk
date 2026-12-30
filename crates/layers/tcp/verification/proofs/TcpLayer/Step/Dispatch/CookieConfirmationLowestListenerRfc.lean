import TcpLayer.Step.Dispatch.FindForLowestListenerRfc
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Cookie.CookieOf
import StorageLaws

/-! # A cookie confirmation is seated in the listener that takes it

RFC 4987 §3.6: the <ACK> that confirms a cookie rebuilds the connection's
state into a TCB. `take_general` looks the segment up (`Tcp.find_for`) and,
on the row it finds, runs `open_cookie_listener` before the row takes the
segment. With several passive OPENs listening on the port and no connection
for the pair, `find_for` names the lowest row in LISTEN that awaits it and is
bound to the segment's address, else the lowest that awaits it
(`find_for_lowest_listener_rfc`, RFC 9293 `Lookup.Dispatch`, `.listen`).

`cookie_confirmation_lowest_listener_rfc`: the confirmation is seated in that
row. `find_for` answers it, and `open_cookie_listener` on it, for a host with
a key, an <ACK> without SYN or RST that confirms a cookie (`cookie_of`) and a
route with room for a segment, seats it there: the row (the one in LISTEN
the lookup found) accepts the rebuilt <SYN> (SEG.SEQ-1, SYN only, the
confirmation's window, the cookie's MSS and no other option), puts its
window edge at RCV.NXT, takes SEG.ACK-1 as its ISS, has its <SYN,ACK>
marked sent (SND.NXT = SND.MAX = ISS+1), and is written back to that slot;
nothing else on the host changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerDispatch

/-- A connection's `Ends` as `rfc/tcp`'s `Lookup.Pair AddressesRoutes.Address`. -/
local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

/-- What a row in `LISTEN` awaits, as `rfc/tcp`'s `Lookup.Awaits`. -/
local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

/-- The `Lookup.Records` of a list of optional rows. -/
local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

variable {M Bf Rn Rw Ow : Type}

/-- RFC 4987 §3.6 with RFC 9293 §3.9.1.1 and §3.10.7 (`Lookup.Dispatch`,
`.listen`): for any host `s` whose rows arena holds the list `rs`, a segment
from `net` with source port `sp` and destination port `dp` (the connection
ends `ends`) that `Lookup.Dispatch` gives to the row `r` in LISTEN at `i`,
before every other row in LISTEN that awaits it (`r` bound to the segment's
address and the other to none, or both alike and `i` lower), is looked up to row `i`
(`Tcp.find_for`); and when it is a cookie confirmation on a host with a key
(an <ACK> without SYN or RST that `cookie_of` reads a cookie from, over a
route with room for a segment at the device MTU it is seated at: `mtu`, or
with none the MTU `take_cookie_ack` stashed in `cookie_ack_mtu`, whose rebuilt <SYN> TCP would not ignore at
IP's verdicts `syns`: RFC 9293 §3.9.2.3, MUST-57 and MUST-63),
`open_cookie_listener` on that row seats it
there: the row `r` accepts the rebuilt <SYN> with the cookie's MSS, announces
its window, takes SEG.ACK-1 as its ISS, has its <SYN,ACK> sent, and is
written back to slot `i`. -/
theorem cookie_confirmation_lowest_listener_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends) (arr : TcpProtoSpec.Arrival) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (i : Usize) (r : conn.Conn Bf Rn) (hi : rs[i.val]? = some (some r))
    (listens : r.incarnation.state = .Listen)
    (dispatch : TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr
      (.listen (rowAwaits r)))
    (first : ∀ (j : Nat) (r' : conn.Conn Bf Rn), j ≠ i.val → rs[j]? = some (some r') →
      r'.incarnation.state = .Listen → (rowAwaits r').takes (endsPair ends) →
      (r.bound ≠ .Any ∧ r'.bound = .Any) ∨ ((r.bound = .Any ↔ r'.bound = .Any) ∧ i.val < j)) :
    Tcp.find_for mem s net sp dp = ok (some i) ∧
    ∀ (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (syns : Syns) (now : U64)
      (mtu : U32)
      (codec : cookie.CookieCodec) (peerMss : U16) (peerIsn : U32) (route : U64) (s' : Tcp M Bf Rn Rw Ow),
      Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst →
      decoded.fields.source_port = sp → decoded.fields.destination_port = dp →
      s.cookies = some codec →
      sg.flags &&& ((arrive.SYN ||| arrive.ACK) ||| arrive.RST) = arrive.ACK →
      cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, peerIsn)) →
      conn.device_mss ends.network (if mtu = 0#u32 then s.cookie_ack_mtu else mtu) = ok route →
      route ≠ 0#u64 →
      syn_ignored_at syns net = ok false → mapped_source net = ok false →
      fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s i net decoded sg syns now mtu = ok s' →
      ∃ (back : Option (conn.Conn Bf Rn) → Rw) (accepted : conn.Conn Bf Rn) (ackOwed : Bool)
        (seatedRow : conn.Conn Bf Rn) (sent : U64),
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
          ok (some r, back) ∧
        user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst r (some peerMss) none
          fictionet_proto_tcp.segment.Permitted.No
          { sg with
            seq := peerIsn,
            ack := 0#u32,
            flags := arrive.SYN,
            urgent := 0#u16,
            «at» := 0#usize,
            text := 0#usize,
            stamps := none } ends now (if mtu = 0#u32 then s.cookie_ack_mtu else mtu) = ok accepted ∧
        user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { accepted with
            incarnation :=
              { accepted.incarnation with
                ack_owed := ackOwed,
                recv := { accepted.incarnation.recv with edge := accepted.incarnation.recv.next } } }
          (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow ∧
        seatedRow.incarnation.send.iss + 1#u64 = ok sent ∧
        ∃ (rto : U64) (armed : conn.Conn Bf Rn),
          conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { seatedRow with
              incarnation :=
                { seatedRow.incarnation with
                  send := { seatedRow.incarnation.send with next := sent, max := sent } } } = ok rto ∧
          conn.Conn.set_retransmit mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { seatedRow with
              incarnation :=
                { seatedRow.incarnation with
                  send := { seatedRow.incarnation.send with next := sent, max := sent } } }
            (core.num.U64.saturating_add now rto) = ok armed ∧
          s' = { s with rows := back (some { armed with incarnation := { armed.incarnation with resend := conn.Resend.No } }) } := by
  refine ⟨find_for_lowest_listener_rfc s rs net sp dp ends hends arr count hcnt hlen hrow i r hi
    listens dispatch first, ?_⟩
  intro decoded sg syns now mtu codec peerMss peerIsn route s' lawful hsp hdp keyed bits cookie hroute nonzero
    admitted unmapped seat
  subst hsp hdp
  have iLen : i.val < rs.length := (List.getElem?_eq_some_iff.mp hi).1
  have rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) := by
    rw [hrow i iLen, hi]; rfl
  obtain ⟨o, back0, read, write⟩ := lawful.1 s.rows i
  rw [rowAt] at read
  cases Library.ok_inj read
  cases (TcpEffect.open_cookie_listener_effect mem s i net decoded sg syns now mtu s').mp seat with
  | noKey key => rw [keyed] at key; cases key
  | flags _ bits' => exact absurd bits bits'
  | noRow _ _ slot => rw [rowAt] at slot; cases Library.ok_inj slot
  | notListen _ _ slot state =>
    rw [rowAt] at slot
    cases Library.ok_inj slot
    exact absurd listens state
  | noCookie _ _ _ _ readEnds cookie' =>
    rw [hends] at readEnds
    cases Library.ok_inj readEnds
    rw [cookie] at cookie'
    cases Library.ok_inj cookie'
  | noRoute _ _ _ _ readEnds _ route' =>
    rw [hends] at readEnds
    cases Library.ok_inj readEnds
    rw [TcpEffect.device_mss_eq] at hroute
    cases Library.ok_inj hroute
    exact absurd route' nonzero
  | synIgnored _ _ _ _ _ _ _ ignored =>
    rw [TcpEffect.mapped_source_eq] at unmapped
    simp [admitted, Library.ok_inj unmapped] at ignored
  | vacant _ _ _ _ _ _ _ _ slotMut =>
    rw [write] at slotMut
    cases Library.ok_inj slotMut
  | @seated codec' row listener accepted seatedRow ends' peerMss' peerIsn' back free sent key _ slot _
      readEnds cookie' _ _ slotMut acceptSyn room seatIss synAckEnd =>
    rw [hends] at readEnds
    cases Library.ok_inj readEnds
    rw [cookie] at cookie'
    cases Library.ok_inj cookie'
    rw [write] at slotMut
    cases Library.ok_inj slotMut
    let t0 := { seatedRow.incarnation.timers with
      retransmit := core.num.U64.saturating_add now (TcpEffect.rtoMs seatedRow) }
    let armed := { seatedRow with
      incarnation :=
        { seatedRow.incarnation with
          send := { seatedRow.incarnation.send with next := sent, max := sent },
          timers := { t0 with wake := TcpEffect.wakeOf t0 } } }
    refine ⟨_, accepted, _, seatedRow, sent, write, acceptSyn, seatIss, synAckEnd,
      TcpEffect.rtoMs seatedRow, armed, ?_, ?_, rfl⟩
    · exact TcpEffect.rto_ms_eq _ _ _ _ _
    · rw [conn.Conn.set_retransmit_eq]

#print axioms cookie_confirmation_lowest_listener_rfc

end TcpLayerDispatch
