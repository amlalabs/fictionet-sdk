import TcpLayer.Lemmas.Handshake.Cookie.Stash.NoSyn
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Tcp.TakeGeneral

/-! # A segment a listener ignores reads no device MTU on the listener

`listen_with_mtu` (`lib.rs`) answers nothing to a segment with RST, and with
neither RST nor ACK it accepts only a SYN without FIN: the device MTU is read
there alone. `syn_would_owe_reset` reads it for a listener only for a SYN
without RST and FIN. So for a segment with RST, or with neither RST nor ACK
and either no SYN or a FIN (`ListenIgnores`), the step on a listener reads no
MTU (`atRow_listen_ignored`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerListenIgnoredMtu

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The flags a listener answers with nothing: RST, or neither RST nor ACK
with no SYN or with FIN. -/
def ListenIgnores (sg : arrive.Seg) : Prop :=
  (sg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((sg.flags &&& arrive.RST) = 0#u8 ∧
    (sg.flags &&& arrive.ACK) = 0#u8 ∧
    ((sg.flags &&& arrive.SYN) = 0#u8 ∨ (sg.flags &&& arrive.FIN) ≠ 0#u8))

theorem listen_with_mtu_ignored {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (mtu : U32) (ignore : ListenIgnores sg) :
    listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now mtu =
      listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now 0#u32 := by
  rcases ignore with reset | ⟨notReset, notAck, noSyn | fin⟩
  · unfold listen_with_mtu
    simp only [TcpLayerHas.has_eq, bne_iff_ne.mpr reset, bind_ok, ↓reduceIte]
  · exact TcpLayerCookieStash.listen_with_mtu_noSyn i1 i2 i3 i4 row key mss ws sack sg ends now mtu
      noSyn
  · unfold listen_with_mtu
    simp [TcpLayerHas.has_eq, notReset, notAck, bne_iff_ne.mpr fin]

theorem arrive_row_with_mtu_ignored {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (ce twOffers : Bool) (now : U64) (mtu mtu' : U32)
    (ignore : ListenIgnores sg) :
    arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu =
      arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu' := by
  have toMtu : ∀ (r : conn.Conn B E) (ends : conn.Ends),
      fictionet_layer_tcp.listen i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now =
      listen_with_mtu i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now 0#u32 := fun _ _ => rfl
  unfold arrive_row_with_mtu
  simp only [toMtu, listen_with_mtu_ignored i1 i2 i3 i4 _ key _ _ _ sg _ now _ ignore, ite_self]

/-- A listener owes no reset to a segment it ignores, at any MTU. -/
theorem syn_would_owe_reset_listen_ignored {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row h.rows at_ = ok (some row))
    (listens : row.incarnation.state = .Listen) (sg : arrive.Seg) (mss : Option U16)
    (net : fictionet_proto_tcp.segment.Network) (mtu : U32) (ignore : ListenIgnores sg) :
    Tcp.syn_would_owe_reset mem h at_ sg mss net mtu = ok false := by
  rcases ignore with reset | ⟨notReset, _, noSyn | fin⟩
  · unfold Tcp.syn_would_owe_reset
    simp only [TcpLayerHas.has_eq, bne_iff_ne.mpr reset, bind_ok, ↓reduceIte, ite_self]
  · unfold Tcp.syn_would_owe_reset
    simp only [TcpLayerCookieStash.has_syn_false noSyn, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · unfold Tcp.syn_would_owe_reset
    simp [TcpLayerHas.has_eq, notReset, rowAt, listens, bne_iff_ne.mpr fin]

/-- An `AtRow` on a listener, for a segment the listener ignores, reads no MTU. -/
theorem atRow_listen_ignored {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row h.rows at_ = ok (some row))
    (listens : row.incarnation.state = .Listen) (ignore : ListenIgnores sg)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t := by
  have hx' := fun m => TcpEffect.time_wait_handoff_non_tw_eq mem h at_ network
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss m row rowAt
    (by rw [listens]; nofun)
  have hx := hx' mtu
  have sw := fun m => syn_would_owe_reset_listen_ignored mem rowAt listens sg decoded.options.mss
    network m ignore
  cases run with
  | refused handoff view full would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    exact .refused (hx' mtu') view full would
  | refusedSyn handoff view full noRow would =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    have e := (sw mtu).symm.trans would
    simp at e
  | taken handoff view room hand arrive =>
    rw [hx] at handoff
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff)
    cases hand with
    | vacant hnd => cases hnd
    | live hnd => cases hnd
    | none _ =>
      refine .taken (hx' mtu') view (fun full => ⟨(room full).1, sw mtu'⟩) (.none rfl) ?_
      cases arrive with
      | vacant slot => exact .vacant slot
      | live slot arrived finish fields owe =>
        refine .live slot ?_ finish fields owe
        rw [arrive_row_with_mtu_ignored _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtu' mtu ignore]
        exact arrived

end TcpLayerListenIgnoredMtu
