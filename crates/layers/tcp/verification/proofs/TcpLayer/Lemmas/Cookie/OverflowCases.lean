import TcpLayer.Lemmas.Cookie.OverflowTotal
import TcpLayer.Lemmas.Cookie.OverflowNone
import TcpLayer.Effect.Cookie.SentAt

/-! # What `cookie_overflow` answers, for a step that found no row

`cookie_overflow` on a host with lawful storage answers one of four things
(`overflow_cases`): nothing, with the host unchanged (the CLOSED path); a
queued cookie <SYN,ACK> (`Cookie`); a held confirmation (`Dropped`, host
unchanged); or the owed ring full at a cookie (`Untaken`, the arena written
back unchanged). A host with the same rows, cookie key, last cookie time and
owed ring gets the same answer (`overflow_some_congr`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieCongr

variable {M Bf Rn Rw Ow : Type}

theorem queue_owed_congr {mem : memory.Memory M Bf Rn Rw Ow} {a b sb : Tcp M Bf Rn Rw Ow} {item : Owed}
    {done : Bool} (owed : a.owed = b.owed) (start : a.owed_start = b.owed_start)
    (len : a.owed_len = b.owed_len)
    (h : Tcp.queue_owed mem b item = ok (done, sb)) :
    ∃ sa, Tcp.queue_owed mem a item = ok (done, sa) := by
  generalize hr : (done, sb) = r at h
  cases (TcpEffect.queue_owed_effect mem b item r).mp h with
  | full asMut noRoom =>
    cases hr
    exact ⟨_, (TcpEffect.queue_owed_effect mem a item _).mpr
      (.full (by rw [owed]; exact asMut) (by rw [len]; exact noRoom))⟩
  | queued asMut room sum wrap write grow =>
    cases hr
    exact ⟨_, (TcpEffect.queue_owed_effect mem a item _).mpr
      (.queued (by rw [owed]; exact asMut) (by rw [len]; exact room) (by rw [start, len]; exact sum)
        wrap write (by rw [len]; exact grow))⟩

/-- A host with the same rows, cookie key, last cookie time and owed ring
gets the same answer from `cookie_overflow`. -/
theorem overflow_some_congr {mem : memory.Memory M Bf Rn Rw Ow} {a b s2 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32} {x : Arrived}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j)
    (cookies : a.cookies = b.cookies) (sentAt : a.cookieSentAt = b.cookieSentAt)
    (owed : a.owed = b.owed) (start : a.owed_start = b.owed_start) (len : a.owed_len = b.owed_len)
    (h : cookie.Tcp.cookie_overflow mem b network decoded seg now mtu = ok (some x, s2)) :
    ∃ s2', cookie.Tcp.cookie_overflow mem a network decoded seg now mtu = ok (some x, s2') := by
  have eff := TcpEffect.Cookie.cookie_overflow_effect mem a network decoded seg now mtu
  generalize hr : ((some x, s2) : Option Arrived × Tcp M Bf Rn Rw Ow) = r at h
  have slot := fun {o} (q : Tcp.persistent_listener_slot mem b network decoded.fields.destination_port = ok o) =>
    persistent_listener_slot_congr (s1 := b) (s2 := a) count rows q
  cases (TcpEffect.Cookie.cookie_overflow_effect mem b network decoded seg now mtu r).mp h with
  | noKey _ => cases hr
  | unbound _ _ => cases hr
  | stray _ _ _ _ _ => cases hr
  | mapped k sl e sy mp =>
    cases hr
    exact ⟨_, (eff _).mpr (.mapped (cookies.trans k) (slot sl) e sy mp)⟩
  | noRoute _ _ _ _ _ _ _ => cases hr
  | noBucket _ _ _ _ _ _ _ _ => cases hr
  | held k sl e ns c =>
    cases hr
    exact ⟨_, (eff _).mpr (.held (cookies.trans k) (slot sl) e ns (cookie_of_congr cookies sentAt c))⟩
  | queued k sl e sy d rm sa row q um =>
    cases hr
    obtain ⟨_, q'⟩ := queue_owed_congr owed start len q
    exact ⟨_, (eff _).mpr (.queued (cookies.trans k) (slot sl) e sy d rm sa ((rows _).trans row) q' um)⟩
  | full k sl e sy d rm sa row q um =>
    cases hr
    obtain ⟨_, q'⟩ := queue_owed_congr owed start len q
    exact ⟨_, (eff _).mpr (.full (cookies.trans k) (slot sl) e sy d rm sa ((rows _).trans row) q' um)⟩

/-- The four answers. -/
theorem overflow_cases {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {now : U64} {mtu : U32}
    {r : Option Arrived}
    (h : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (r, s2)) :
    (r = none ∧ s2 = s) ∨ r = some .Cookie ∨ (r = some .Dropped ∧ s2 = s) ∨
      (r = some .Untaken ∧ (owedLaw laws).view s2.owed = (owedLaw laws).view s.owed ∧
        s2 = { s with owed := s2.owed }) := by
  generalize hr : (r, s2) = p at h
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu p).mp h with
  | noKey _ => cases hr; exact .inl ⟨rfl, rfl⟩
  | unbound _ _ => cases hr; exact .inl ⟨rfl, rfl⟩
  | stray _ _ _ _ _ => cases hr; exact .inl ⟨rfl, rfl⟩
  | mapped _ _ _ _ _ => cases hr; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | noRoute _ _ _ _ _ _ _ => cases hr; exact .inl ⟨rfl, rfl⟩
  | noBucket _ _ _ _ _ _ _ _ => cases hr; exact .inl ⟨rfl, rfl⟩
  | held _ _ _ _ _ => cases hr; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | queued _ _ _ _ _ _ _ _ _ _ => cases hr; exact .inr (.inl rfl)
  | full _ _ _ _ _ _ _ _ q _ =>
    cases hr
    refine .inr (.inr (.inr ⟨rfl, ?_⟩))
    obtain ⟨back', hmut, hback⟩ := (owedLaw laws).as_mut s.owed
    generalize hq : (false, s2) = p' at q
    cases (TcpEffect.queue_owed_effect mem s _ p').mp q with
    | full asMut _ =>
      cases hq
      rw [hmut] at asMut
      obtain ⟨hplaces, hbk⟩ := Prod.mk.inj (Library.ok_inj asMut)
      subst hplaces hbk
      exact ⟨hback _ rfl, rfl⟩
    | queued _ _ _ _ _ _ => cases hq

end TcpLayerCookieCongr
