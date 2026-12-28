import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Arrive.Has

/-! # A LISTEN row and a segment it accepts no connection from: no MTU read

A LISTEN row reads the device MTU only for a segment with SYN and without
RST, ACK and FIN: `listen_with_mtu` accepts the connection with the device
MSS, and `syn_would_owe_reset` (for SYN without RST and FIN) checks the device
MSS leaves room. For every other segment (`NoAccept`) the row's arrival
(`AtRow`) is the same at every MTU (`atRow_listen_mtu`): `listen_with_mtu`
returns before the MTU, and where `syn_would_owe_reset` reads it (SYN with ACK)
the row owes a reset anyway, so the call never reads that answer.

`take_general_listen_mtu`: a run of the general path at MTU 0 on a host whose
lookup names a LISTEN row the tick leaves open, whose confirm hook leaves the
host at MTU 0 and at `mtu`, is the run at `mtu`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace TcpLayerCookieListenMtu

variable {M Bf Rn Rw Ow : Type}

/-- The flags of a segment a LISTEN row accepts no connection from: RST, or
ACK, or no SYN, or FIN. -/
def NoAccept (flags : U8) : Prop :=
  ((flags &&& arrive.RST) != 0#u8) = true ∨ ((flags &&& arrive.ACK) != 0#u8) = true ∨
    ((flags &&& arrive.SYN) != 0#u8) = false ∨ ((flags &&& arrive.FIN) != 0#u8) = true

theorem listen_with_mtu_free {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (mtu : U32) (free : NoAccept sg.flags) :
    listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now mtu =
      listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now 0#u32 := by
  unfold listen_with_mtu
  simp only [TcpLayerHas.has_eq, bind_ok]
  rcases free with h | h | h | h <;> simp [h]

theorem arrive_row_with_mtu_free {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (ce twOffers : Bool) (now : U64) (mtu mtu' : U32) (free : NoAccept sg.flags) :
    arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu =
      arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu' := by
  have toMtu : ∀ (r : conn.Conn B E) (ends : conn.Ends),
      fictionet_layer_tcp.listen i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now =
      listen_with_mtu i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now 0#u32 := fun _ _ => rfl
  unfold arrive_row_with_mtu
  simp only [toMtu, listen_with_mtu_free i1 i2 i3 i4 _ key _ _ _ sg _ now _ free, ite_self]

/-- `syn_would_owe_reset` reads no MTU for RST, no SYN or FIN. -/
theorem syn_would_owe_reset_free (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network)
    (mtu mtu' : U32)
    (free : ((sg.flags &&& arrive.RST) != 0#u8) = true ∨ ((sg.flags &&& arrive.SYN) != 0#u8) = false ∨
      ((sg.flags &&& arrive.FIN) != 0#u8) = true) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem s at_ sg mss net mtu' := by
  unfold Tcp.syn_would_owe_reset
  simp only [TcpLayerHas.has_eq, bind_ok]
  rcases free with h | h | h <;> simp [h]

/-- **A LISTEN row's arrival of a segment it accepts no connection from reads
no MTU.** -/
theorem atRow_listen_mtu (mem : memory.Memory M Bf Rn Rw Ow) {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row h.rows at_ = ok (some row))
    (lis : row.incarnation.state = .Listen) (free : NoAccept sg.flags)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t := by
  have ntw : row.incarnation.state ≠ .TimeWait := by rw [lis]; intro e; cases e
  obtain ⟨x, hx, hx'⟩ := TcpLayerArriveSynMtu.time_wait_handoff_quiet mem rowAt ntw network
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss mtu
  -- Where the reset check reads the MTU, the row owes a reset.
  have sw : (∀ {b : Bool}, Tcp.syn_would_owe_reset mem h at_ sg decoded.options.mss network mtu = ok b →
        Tcp.syn_would_owe_reset mem h at_ sg decoded.options.mss network mtu' = ok b) ∨
      Tcp.row_would_owe_reset mem h at_ sg = ok true := by
    by_cases wide : ((sg.flags &&& arrive.RST) != 0#u8) = true ∨
        ((sg.flags &&& arrive.SYN) != 0#u8) = false ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true
    · exact .inl fun e => (syn_would_owe_reset_free mem h at_ sg _ network mtu' mtu wide).trans e
    · right
      have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
        by_contra ne
        exact wide (.inl (by simp [ne]))
      have ack : ((sg.flags &&& arrive.ACK) != 0#u8) = true := by
        rcases free with e | e | e | e
        · rw [noRst] at e; cases e
        · exact e
        · exact absurd (.inr (.inl e)) wide
        · exact absurd (.inr (.inr e)) wide
      rw [TcpLayerRowWouldOweReset.listen_eq mem rowAt lis noRst, ack]
  cases run with
  | refused handoff view full would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    exact .refused (hx' mtu') view full would
  | refusedSyn handoff view full noRow would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    rcases sw with sw | owes
    · exact .refusedSyn (hx' mtu') view full noRow (sw would)
    · have e := noRow.symm.trans owes
      simp at e
  | taken handoff view room hand arrive =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    refine .taken (hx' mtu') view (fun full => ?_) hand ?_
    · rcases sw with sw | owes
      · exact ⟨(room full).1, sw (room full).2⟩
      · have e := (room full).1.symm.trans owes
        simp at e
    · cases arrive with
      | vacant slot => exact .vacant slot
      | live slot arrived settle fields owe =>
        refine .live slot ?_ settle fields owe
        rw [arrive_row_with_mtu_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtu' mtu free]
        exact arrived

/-- **The general path to a LISTEN row that accepts nothing, at any MTU.** A
run at MTU 0 on `s0` (clock at `eff`) whose lookup names the LISTEN row at
`at_`, whose tick leaves it open in `s2`, and whose confirm hook leaves `s2`
at MTU 0 and at `mtu`, is the run at `mtu`. -/
theorem take_general_listen_mtu (mem : memory.Memory M Bf Rn Rw Ow) {s0 s2 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {eff : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (hclk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (htick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2))
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row))
    (lis : row.incarnation.state = .Listen) (free : NoAccept sg.flags)
    (quiet0 : cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg syns eff 0#u32 = ok s2)
    (quiet : cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg syns eff mtu = ok s2)
    (h : Tcp.take_general mem s0 net bytes syns ce eff = ok (r, t)) :
    Tcp.take_general_with_mtu mem s0 net bytes syns ce eff mtu = ok (r, t) := by
  apply of_run_with_mtu mem
  cases to_run mem h with
  | dropped c decode => exact .dropped c decode
  | ignored c decode seg ignore => exact .ignored c decode seg ignore
  | @kept eff' s1 decoded' sg' _ _ c decode seg keep found =>
    rw [hclk] at c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
    rw [hdec] at decode
    injection Library.ok_inj decode with same
    subst same
    rw [hseg] at seg
    obtain rfl := Library.ok_inj seg
    refine .kept hclk hdec hseg keep ?_
    rw [hfind] at found ⊢
    cases found with
    | untaken find => simp at find
    | closed find => simp at find
    | cookie find => simp at find
    | row find tick confirm atRow =>
      obtain rfl := Option.some.inj (Library.ok_inj find)
      rw [htick] at tick
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj tick)
      rw [quiet0] at confirm
      obtain rfl := Library.ok_inj confirm
      exact .row rfl htick quiet (atRow_listen_mtu mem rowAt lis free atRow)
    | gone find tick =>
      obtain rfl := Option.some.inj (Library.ok_inj find)
      rw [htick] at tick; cases (Prod.mk.inj (Library.ok_inj tick)).1
    | goneClosed find tick =>
      obtain rfl := Option.some.inj (Library.ok_inj find)
      rw [htick] at tick; cases (Prod.mk.inj (Library.ok_inj tick)).1
    | goneCookie find tick =>
      obtain rfl := Option.some.inj (Library.ok_inj find)
      rw [htick] at tick; cases (Prod.mk.inj (Library.ok_inj tick)).1
    | moved find tick =>
      obtain rfl := Option.some.inj (Library.ok_inj find)
      rw [htick] at tick; cases (Prod.mk.inj (Library.ok_inj tick)).1

end TcpLayerCookieListenMtu
