import Pool
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Tcp.QueueOwed

/-! # The answers of `cookie_overflow`, read with one owed-ring law

`takeGeneral` answers what `cookie_overflow` answered when no row takes the
segment and the port is kept by SYN cookies (RFC 4987 §3.6).

* `overflow_answer`: the answer is `Cookie` (a cookie <SYN,ACK> queued),
  `Dropped` (a confirmation held) or `Untaken` (the owed ring full at a
  cookie); never `Closed` or `Row`.
* `overflow_untaken`: on `Untaken` the host is the one the call started from
  with its owed ring written back as it was read (the same contents), and the
  ring was full.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookie

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What `cookie_overflow` answers when it answers. -/
theorem overflow_answer {s s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {now : U64} {mtu : U32}
    {x : Arrived}
    (h : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (some x, s2)) :
    x = .Cookie ∨ x = .Dropped ∨ x = .Untaken := by
  generalize hr : ((some x, s2) : Option Arrived × Tcp M Bf Rn Rw Ow) = p at h
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu p).mp h <;>
    cases hr
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- On `Untaken`, `cookie_overflow` wrote the owed ring back as it read it,
which was full. -/
theorem overflow_untaken
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {s s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {now : U64} {mtu : U32}
    (h : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (some .Untaken, s2)) :
    s2 = { s with owed := s2.owed } ∧ lw.view s2.owed = lw.view s.owed ∧
      (lw.view s.owed).length ≤ s.owed_len.val := by
  generalize hr : ((some .Untaken, s2) : Option Arrived × Tcp M Bf Rn Rw Ow) = p at h
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu p).mp h with
  | noKey _ => cases hr
  | unbound _ _ => cases hr
  | held _ _ _ _ _ => cases hr
  | stray _ _ _ _ _ => cases hr
  | mapped _ _ _ _ _ => cases hr
  | noRoute _ _ _ _ _ _ _ => cases hr
  | noBucket _ _ _ _ _ _ _ _ => cases hr
  | queued _ _ _ _ _ _ _ _ _ _ => cases hr
  | full _ _ _ _ _ _ _ _ queue _ =>
    cases hr
    obtain ⟨back', asMut', backView⟩ := lw.as_mut s.owed
    generalize hq : (false, s2) = q at queue
    cases (TcpEffect.queue_owed_effect mem s _ q).mp queue with
    | queued _ _ _ _ _ _ => cases hq
    | full asMut noRoom =>
      cases hq
      rw [asMut'] at asMut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
      refine ⟨rfl, backView _ rfl, ?_⟩
      have bound : (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := noRoom
      simpa only [Slice.len_val] using bound

end TcpLayerCookie
