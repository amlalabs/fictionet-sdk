import TcpLayer.Lemmas.Cookie.SlotCongr
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Effect.Cookie.SentAt

/-! # `cookie_overflow` answering nothing, on hosts that read the same

`cookie_overflow` answers nothing (and leaves the host) on a host exactly
when it does on a host with the same rows, cookie key and last cookie time
(`overflow_none_congr`): every outcome that answers nothing reads only those,
and the call's arguments. The no-row step takes "the clocked host's
`cookie_overflow` answers nothing" as its premise in this form
(`OverflowNone`, at the MTU the call passes: the device MTU); a host with no
cookie key meets it (`overflowNone_of_noKey`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieCongr

variable {M Bf Rn Rw Ow : Type}

theorem overflow_none_congr {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j)
    (cookies : a.cookies = b.cookies) (sentAt : a.cookieSentAt = b.cookieSentAt)
    (h : cookie.Tcp.cookie_overflow mem b network decoded seg now mtu = ok (none, b)) :
    cookie.Tcp.cookie_overflow mem a network decoded seg now mtu = ok (none, a) := by
  refine (TcpEffect.Cookie.cookie_overflow_effect mem a network decoded seg now mtu _).mpr ?_
  generalize hr : ((none, b) : Option Arrived × Tcp M Bf Rn Rw Ow) = r at h
  have slot := fun {o} (x : Tcp.persistent_listener_slot mem b network decoded.fields.destination_port = ok o) =>
    persistent_listener_slot_congr (s1 := b) (s2 := a) count rows x
  cases (TcpEffect.Cookie.cookie_overflow_effect mem b network decoded seg now mtu r).mp h with
  | noKey k => exact .noKey (cookies.trans k)
  | unbound k sl => exact .unbound (cookies.trans k) (slot sl)
  | held _ _ _ _ _ => cases hr
  | stray k sl e ns c => exact .stray (cookies.trans k) (slot sl) e ns (cookie_of_congr cookies sentAt c)
  | mapped _ _ _ _ _ => cases hr
  | noRoute k sl e sy d sm um => exact .noRoute (cookies.trans k) (slot sl) e sy d sm um
  | noBucket k sl e sy d rm sa um => exact .noBucket (cookies.trans k) (slot sl) e sy d rm sa um
  | queued _ _ _ _ _ _ _ _ _ _ => cases hr
  | full _ _ _ _ _ _ _ _ _ _ => cases hr

/-- The clocked host of a call that found no row (any host with the rows,
key and last cookie time of `s` with its clock stepped to `eff`) gets no
answer from `cookie_overflow`. -/
def OverflowNone (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (bytes : Slice U8) (mtu : U32) : Prop :=
  ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
    Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
    TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0 { s with clock := eff } →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    cookie.Tcp.cookie_overflow mem s0 network decoded sg eff mtu = ok (none, s0)

/-- A host with no cookie key gets no answer from `cookie_overflow`. -/
theorem overflowNone_of_noKey {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    (noKey : s.cookies = none) (now : U64) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) (mtu : U32) :
    OverflowNone mem s now network decoded bytes mtu := by
  intro eff s0 sg _ heq _
  exact TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _ (heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans noKey)

/-- One clocked host's answer of nothing is every clocked host's. -/
theorem overflowNone_of_one {mem : memory.Memory M Bf Rn Rw Ow} {s s0 : Tcp M Bf Rn Rw Ow} {now eff : U64}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {bytes : Slice U8} {sg : arrive.Seg} {mtu : U32}
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0 { s with clock := eff })
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (h : cookie.Tcp.cookie_overflow mem s0 network decoded sg eff mtu = ok (none, s0)) :
    OverflowNone mem s now network decoded bytes mtu := by
  intro eff' s0' sg' clock' heq' seg'
  have e1 := Prod.mk.inj (Library.ok_inj (clock.symm.trans clock'))
  obtain rfl := e1.1
  obtain rfl := Library.ok_inj (seg.symm.trans seg')
  exact overflow_none_congr (heq'.2.2.2.2.2.2.2.2.2.2.2.2.1.trans heq.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
    (fun j => (heq'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (heq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).symm)
    (heq'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
    (heq'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm) h

/-- The clocked host of a call that found no row with the owed ring full:
`cookie_overflow` answers nothing, or `Untaken` at a cookie (the ring full)
with the arena written back unchanged. -/
def OverflowUntaken (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (bytes : Slice U8) (mtu : U32) : Prop :=
  ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
    Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
    TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0 { s with clock := eff } →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    cookie.Tcp.cookie_overflow mem s0 network decoded sg eff mtu = ok (none, s0) ∨
    ∃ s2, cookie.Tcp.cookie_overflow mem s0 network decoded sg eff mtu = ok (some .Untaken, s2) ∧
      (TcpLayerTopInv.owedLaw laws).view s2.owed = (TcpLayerTopInv.owedLaw laws).view s0.owed ∧
      s2 = { s0 with owed := s2.owed }

theorem overflowUntaken_of_none {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {bytes : Slice U8} {mtu : U32}
    (h : OverflowNone mem s now network decoded bytes mtu) :
    OverflowUntaken mem laws s now network decoded bytes mtu :=
  fun eff s0 sg c e g => .inl (h eff s0 sg c e g)

end TcpLayerCookieCongr
