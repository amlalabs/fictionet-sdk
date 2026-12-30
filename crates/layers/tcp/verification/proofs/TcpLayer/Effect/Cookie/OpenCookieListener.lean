import Library
import FictionetLayerTcp
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Tcp.MappedSource

/-! # The cookie confirmation step of `take_general`, the one place proofs read it

`take_general` confirms a cookie on the row `at_` the segment was found for,
before the row arrival: when the host has a cookie key and the segment is an
ACK without SYN or RST, it calls `open_cookie_listener` at the device MTU the
confirmation is taken at (`confirmMtu`: the general path's MTU, or with none
the one `take_cookie_ack` put in `cookie_ack_mtu`). `confirm_cookie` is that
step: the test, then the call.

`open_cookie_listener` does nothing unless the row is in LISTEN, the segment
confirms a cookie this host sent (`cookie_of`), the route leaves room for a
segment (`device_mss`), TCP would not ignore the SYN the cookie stood for
(`syn_ignored_at` with IP's verdicts `syns`: RFC 9293 §3.9.2.3, MUST-57 and
MUST-63; the SYN arrives as the ACK did), and the source is not an IPv4-mapped
IPv6 address (`mapped_source`). Otherwise it seats the connection
the cookie stood for on that row: the row accepts the SYN the cookie answered
(`accept_syn_with_mtu` on `rebuiltSynSeg`, with the MSS the cookie carried and
no other option), its window edge is put at RCV.NXT (the cookie SYN,ACK
offered window 0), it owes an ACK when it has receive room, its ISS is seated
at SEG.ACK - 1 (`seat_iss`), and SND.NXT and SND.MAX are put at ISS + 1: the
SYN,ACK is the one already sent. The row is left in SYN-RECEIVED for the
ordinary arrival to take the ACK.

`open_cookie_listener_effect` states a run of `confirm_cookie` as
`OpenCookieListenerRun`. It is the only proof that unfolds `cookie.Tcp.confirm_cookie`
and `cookie.Tcp.open_cookie_listener`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The SYN, ACK and RST bits of a segment's flags: a cookie confirmation has
only ACK among them. -/
def confirmBits (flags : U8) : U8 := flags &&& ((arrive.SYN ||| arrive.ACK) ||| arrive.RST)

/-- The device MTU a cookie is confirmed at: the general path's `mtu`, or
with none the one `take_cookie_ack` put in `cookie_ack_mtu`. -/
def confirmMtu (s : Tcp M Bf Rn Rw Ow) (mtu : U32) : U32 :=
  if mtu = 0#u32 then s.cookie_ack_mtu else mtu

/-- The SYN a cookie confirmation `sg` stands for: one before its sequence
number, SYN only, the confirmation's window, nothing else. -/
def rebuiltSynSeg (sg : arrive.Seg) (peerIsn : U32) : arrive.Seg :=
  { sg with
    seq := peerIsn,
    ack := 0#u32,
    flags := arrive.SYN,
    urgent := 0#u16,
    «at» := 0#usize,
    text := 0#usize,
    stamps := none }

/-- The accepted row with its window edge at RCV.NXT: the cookie SYN,ACK
offered window 0. -/
def cookieEdged (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { row with
    incarnation :=
      { row.incarnation with
        recv := { row.incarnation.recv with edge := row.incarnation.recv.next } } }

/-- Whether the seated row owes an ACK: it does when it has receive room
`free` to announce, else it keeps what the accepted row owed. -/
def cookieAckOwed (row : conn.Conn Bf Rn) (free : U64) : Bool :=
  if free != 0#u64 then true else row.incarnation.ack_owed

/-- The accepted row with its window edge at RCV.NXT and its ACK owed as
`ackOwed`. -/
def cookieAnnounced (row : conn.Conn Bf Rn) (ackOwed : Bool) : conn.Conn Bf Rn :=
  { row with
    incarnation :=
      { row.incarnation with
        ack_owed := ackOwed,
        recv := { row.incarnation.recv with edge := row.incarnation.recv.next } } }

/-- The seated row with its SYN,ACK sent (SND.NXT = SND.MAX = `sent`) and its
retransmission timer armed at `now + rto_ms` (settled). -/
def cookieSynAckSent (row : conn.Conn Bf Rn) (sent now : U64) : conn.Conn Bf Rn :=
  let t0 := { row.incarnation.timers with
    retransmit := core.num.U64.saturating_add now (rtoMs row) }
  { row with
    incarnation :=
      { row.incarnation with
        resend := conn.Resend.No,
        send := { row.incarnation.send with next := sent, max := sent },
        timers := { t0 with wake := wakeOf t0 } } }

/-- What a run of `open_cookie_listener` on the host `s` left: the host as it
was (one constructor per reason), or the row `at_` seated. -/
inductive OpenCookieListenerRun (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (syns : Syns) (now : U64) (mtu : U32) : Tcp M Bf Rn Rw Ow → Prop
  /-- The host has no cookie key. -/
  | noKey (key : s.cookies = none) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The segment is not an ACK without SYN and RST. -/
  | flags {codec : cookie.CookieCodec} (key : s.cookies = some codec)
      (bits : confirmBits sg.flags ≠ arrive.ACK) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The slot holds no row. -/
  | noRow {codec : cookie.CookieCodec} (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The row is not in LISTEN. -/
  | notListen {codec : cookie.CookieCodec} {row : conn.Conn Bf Rn} (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state ≠ .Listen) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The segment confirms no cookie. -/
  | noCookie {codec : cookie.CookieCodec} {row : conn.Conn Bf Rn} {ends : conn.Ends}
      (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state = .Listen)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok none) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The route leaves no room for a segment. -/
  | noRoute {codec : cookie.CookieCodec} {row : conn.Conn Bf Rn} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
      (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state = .Listen)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, peerIsn)))
      (route : deviceMss ends.network (confirmMtu s mtu) = 0#u64) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The SYN the cookie stood for is one TCP ignores (`syn_ignored_at`: IP's
  verdicts `syns`, the addresses of `network`), or its source is an
  IPv4-mapped address. -/
  | synIgnored {codec : cookie.CookieCodec} {row : conn.Conn Bf Rn} {ends : conn.Ends}
      {peerMss : U16} {peerIsn : U32}
      (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state = .Listen)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, peerIsn)))
      (route : deviceMss ends.network (confirmMtu s mtu) ≠ 0#u64)
      (ignored : syn_ignored_at syns network = ok true ∨
        syn_ignored_at syns network = ok false ∧ mappedOf network = true) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu s
  /-- The slot is empty when taken for writing: written back empty. -/
  | vacant {codec : cookie.CookieCodec} {row : conn.Conn Bf Rn} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
      {back : Option (conn.Conn Bf Rn) → Rw}
      (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state = .Listen)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, peerIsn)))
      (route : deviceMss ends.network (confirmMtu s mtu) ≠ 0#u64)
      (admitted : syn_ignored_at syns network = ok false ∧ mappedOf network = false)
      (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (none, back)) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu { s with rows := back none }
  /-- The confirmation is seated: the listening row accepts the rebuilt SYN
  with the cookie's MSS, announces its window, takes SEG.ACK - 1 as its ISS and
  has its SYN,ACK sent. -/
  | seated {codec : cookie.CookieCodec} {row listener accepted seatedRow : conn.Conn Bf Rn}
      {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {back : Option (conn.Conn Bf Rn) → Rw} {free sent : U64}
      (key : s.cookies = some codec)
      (bits : confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (state : row.incarnation.state = .Listen)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, peerIsn)))
      (route : deviceMss ends.network (confirmMtu s mtu) ≠ 0#u64)
      (admitted : syn_ignored_at syns network = ok false ∧ mappedOf network = false)
      (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some listener, back))
      (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
        fictionet_proto_tcp.segment.Permitted.No (rebuiltSynSeg sg peerIsn) ends now (confirmMtu s mtu) = ok accepted)
      (room : conn.Conn.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (cookieEdged accepted) = ok free)
      (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (cookieAnnounced accepted (cookieAckOwed accepted free))
        (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
      (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent) :
      OpenCookieListenerRun s at_ network decoded sg syns now mtu
        { s with rows := back (some (cookieSynAckSent seatedRow sent now)) }

/-- A run of `confirm_cookie` is an `OpenCookieListenerRun`. -/
theorem open_cookie_listener_to_run {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (h : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s') :
    OpenCookieListenerRun mem s at_ network decoded sg syns now mtu s' := by
  unfold fictionet_layer_tcp.cookie.Tcp.confirm_cookie at h
  cases key : s.cookies with
  | none =>
    have isSome : core.option.Option.is_some s.cookies = false := by rw [key]; rfl
    simp only [isSome, Bool.false_eq_true, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .noKey key
  | some codec =>
    have isSome : core.option.Option.is_some s.cookies = true := by rw [key]; rfl
    simp only [isSome, ↓reduceIte, lift, bind_ok] at h
    by_cases bits : confirmBits sg.flags = arrive.ACK
    · have test : (sg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK) := bits
      simp only [test, ↓reduceIte] at h
      have hm : (if mtu = 0#u32 then ok s.cookie_ack_mtu else ok mtu : Result U32) =
          ok (confirmMtu s mtu) := by unfold confirmMtu; split <;> rfl
      rw [hm, bind_ok] at h
      unfold cookie.Tcp.open_cookie_listener at h
      obtain ⟨o, slot, h⟩ := Library.bind_ok_inv h
      cases o with
      | none =>
        cases Library.ok_inj h
        exact .noRow key bits slot
      | some row =>
        obtain ⟨listening, readState, h⟩ := Library.bind_ok_inv h
        by_cases state : row.incarnation.state = .Listen
        · rw [state] at readState
          cases Library.ok_inj readState
          simp only [↓reduceIte] at h
          obtain ⟨ends, readEnds, h⟩ := Library.bind_ok_inv h
          obtain ⟨confirmed, cookie, h⟩ := Library.bind_ok_inv h
          cases confirmed with
          | none =>
            cases Library.ok_inj h
            exact .noCookie key bits slot state readEnds cookie
          | some p =>
            rcases p with ⟨peerMss, peerIsn⟩
            dsimp only at h
            obtain ⟨mss, readMss, h⟩ := Library.bind_ok_inv h
            cases Library.ok_inj ((device_mss_eq ends.network (confirmMtu s mtu)).symm.trans readMss)
            by_cases route : deviceMss ends.network (confirmMtu s mtu) = 0#u64
            · simp only [eq_true route, ↓reduceIte] at h
              cases Library.ok_inj h
              exact .noRoute key bits slot state readEnds cookie route
            · simp only [eq_false route, ↓reduceIte] at h
              obtain ⟨ign, readIgn, h⟩ := Library.bind_ok_inv h
              cases ign with
              | true =>
                simp only [↓reduceIte] at h
                cases Library.ok_inj h
                exact .synIgnored key bits slot state readEnds cookie route (.inl readIgn)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, mapped_source_eq, bind_ok] at h
                by_cases mapped : mappedOf network = true
                · simp only [mapped, ↓reduceIte] at h
                  cases Library.ok_inj h
                  exact .synIgnored key bits slot state readEnds cookie route (.inr ⟨readIgn, mapped⟩)
                simp only [mapped] at h
                have admitted := And.intro readIgn (Bool.eq_false_of_not_eq_true mapped)
                obtain ⟨⟨o2, back⟩, slotMut, h⟩ := Library.bind_ok_inv h
                cases o2 with
                | none =>
                  cases Library.ok_inj h
                  exact .vacant key bits slot state readEnds cookie route admitted slotMut
                | some listener =>
                  obtain ⟨accepted, acceptSyn, h⟩ := Library.bind_ok_inv h
                  obtain ⟨free, room, h⟩ := Library.bind_ok_inv h
                  obtain ⟨ackOwed, readOwed, h⟩ := Library.bind_ok_inv h
                  cases Library.ok_inj (((apply_ite ok _ _ _).trans readOwed :
                    (ok (cookieAckOwed accepted free) : Result Bool) = ok ackOwed))
                  obtain ⟨i2, readI2, h⟩ := Library.bind_ok_inv h
                  cases Library.ok_inj readI2
                  obtain ⟨seatedRow, seatIss, h⟩ := Library.bind_ok_inv h
                  obtain ⟨sent, synAckEnd, h⟩ := Library.bind_ok_inv h
                  simp only [rto_ms_eq, bind_ok, lift, conn.Conn.set_retransmit_eq] at h
                  cases Library.ok_inj h
                  exact .seated key bits slot state readEnds cookie route admitted slotMut acceptSyn room
                    seatIss synAckEnd
        · have quiet : listening = false := by
            revert readState state
            cases row.incarnation.state <;> intro readState state <;>
              first
                | exact absurd rfl state
                | exact (Library.ok_inj readState).symm
          subst quiet
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .notListen key bits slot state
    · have test : ¬ (sg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK) := bits
      simp only [test, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .flags key bits

/-- An `OpenCookieListenerRun` is a run of `confirm_cookie`. -/
theorem open_cookie_listener_of_run {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (run : OpenCookieListenerRun mem s at_ network decoded sg syns now mtu s') :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s' := by
  unfold fictionet_layer_tcp.cookie.Tcp.confirm_cookie
  have keyed : ∀ {codec : cookie.CookieCodec}, s.cookies = some codec →
      core.option.Option.is_some s.cookies = true := fun key => by rw [key]; rfl
  have isAck : confirmBits sg.flags = arrive.ACK →
      (sg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK) := fun bits => bits
  have hm : (if mtu = 0#u32 then ok s.cookie_ack_mtu else ok mtu : Result U32) =
      ok (confirmMtu s mtu) := by unfold confirmMtu; split <;> rfl
  cases run with
  | noKey key =>
    have isSome : core.option.Option.is_some s.cookies = false := by rw [key]; rfl
    simp only [isSome, Bool.false_eq_true, ↓reduceIte]
  | flags key bits =>
    have test : ¬ (sg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK) := bits
    simp only [keyed key, ↓reduceIte, lift, bind_ok, test]
  | noRow key bits slot =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold cookie.Tcp.open_cookie_listener
    exact Library.bind_eq_ok.mpr ⟨_, slot, rfl⟩
  | @notListen _ row key bits slot state =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only []
    revert state
    cases row.incarnation.state <;> intro state <;>
      first
        | exact absurd rfl state
        | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  | noCookie key bits slot state readEnds cookie =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only [state, bind_ok, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, readEnds, ?_⟩
    exact Library.bind_eq_ok.mpr ⟨_, cookie, rfl⟩
  | noRoute key bits slot state readEnds cookie route =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only [state, bind_ok, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, readEnds, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, cookie, ?_⟩
    dsimp only
    simp only [device_mss_eq, bind_ok, eq_true route, ↓reduceIte]
    rfl
  | synIgnored key bits slot state readEnds cookie route ignored =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only [state, bind_ok, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, readEnds, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, cookie, ?_⟩
    dsimp only
    simp only [device_mss_eq, bind_ok, eq_false route, ↓reduceIte]
    rcases ignored with ignored | ⟨admitted, mapped⟩
    · refine Library.bind_eq_ok.mpr ⟨_, ignored, ?_⟩
      simp only [↓reduceIte]
    · refine Library.bind_eq_ok.mpr ⟨_, admitted, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, mapped_source_eq, bind_ok, mapped]
  | vacant key bits slot state readEnds cookie route admitted slotMut =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only [state, bind_ok, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, readEnds, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, cookie, ?_⟩
    dsimp only
    simp only [device_mss_eq, bind_ok, eq_false route, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, admitted.1, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, mapped_source_eq, bind_ok, admitted.2]
    exact Library.bind_eq_ok.mpr ⟨_, slotMut, rfl⟩
  | seated key bits slot state readEnds cookie route admitted slotMut acceptSyn room seatIss
      synAckEnd =>
    simp only [keyed key, ↓reduceIte, lift, bind_ok, isAck bits, hm]
    unfold fictionet_layer_tcp.cookie.Tcp.open_cookie_listener
    refine Library.bind_eq_ok.mpr ⟨_, slot, ?_⟩
    simp only [state, bind_ok, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, readEnds, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, cookie, ?_⟩
    dsimp only
    simp only [device_mss_eq, bind_ok, eq_false route, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, admitted.1, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, mapped_source_eq, bind_ok, admitted.2]
    refine Library.bind_eq_ok.mpr ⟨_, slotMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, acceptSyn, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, room, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨cookieAckOwed _ _, (apply_ite ok _ _ _).symm, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, seatIss, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, synAckEnd, ?_⟩
    simp only [rto_ms_eq, bind_ok, lift, conn.Conn.set_retransmit_eq]
    rfl

/-- `confirm_cookie`, stated once: a run leaves `s'` exactly when
`OpenCookieListenerRun` says so. -/
theorem open_cookie_listener_effect (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (syns : Syns) (now : U64) (mtu : U32) (s' : Tcp M Bf Rn Rw Ow) :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s' ↔
      OpenCookieListenerRun mem s at_ network decoded sg syns now mtu s' :=
  ⟨open_cookie_listener_to_run mem, open_cookie_listener_of_run mem⟩

/-- A host without a cookie key is left as it was. -/
theorem open_cookie_listener_no_key (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (syns : Syns) (now : U64) (mtu : U32) (key : s.cookies = none) :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s :=
  open_cookie_listener_of_run mem (.noKey key)

end TcpEffect
