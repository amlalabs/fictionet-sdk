import FictionetLayerTcp.Groups.cookie_Tcp_cookie_of
import TcpLayer.Effect.Cookie.Constants
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Cookie.SentAt

/-! # `Tcp::cookie_of`, the one place proofs read it

`cookie_of` answers the peer MSS a segment confirms when it is the `<ACK>`
of a cookie `<SYN,ACK>`: only after a cookie has been sent (`cookieSentAt`),
only for a segment whose SYN, ACK and RST bits are ACK alone (`ackOnly`), only
while the last cookie is under 120 s old, and only with a key. Then it asks
`validate` whether SEG.ACK-1 is the token of the pair and SEG.SEQ-1 (the
peer's ISN).

`cookie_of_effect` states a run as `CookieOfRun` (`noCookieSent`,
`wrongFlags`, `tooOld`, `noKey`, `validated`). It is the only proof that
unfolds `cookie.Tcp.cookie_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The SYN, ACK and RST bits of a segment's flags. -/
def ackOnly (seg : arrive.Seg) : U8 := seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST)

/-- How long ago the last cookie was sent, saturating at 0. -/
def cookieAge (now sentAt : U64) : U64 := core.num.U64.saturating_sub now sentAt

/-- A run of `Tcp::cookie_of`, one constructor per outcome. -/
inductive CookieOfRun (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (seg : arrive.Seg) (now : U64) :
    Option U16 → Prop
  /-- No cookie has been sent under this key. -/
  | noCookieSent (never : s.cookieSentAt = none) :
      CookieOfRun s ends seg now none
  /-- The segment is not a bare ACK (SYN or RST set, or ACK clear). -/
  | wrongFlags {sentAt : U64} (sent : s.cookieSentAt = some sentAt)
      (flags : ackOnly seg ≠ arrive.ACK) :
      CookieOfRun s ends seg now none
  /-- The last cookie was sent 120 s or more ago. -/
  | tooOld {sentAt : U64} (sent : s.cookieSentAt = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (old : 120000#u64 ≤ cookieAge now sentAt) :
      CookieOfRun s ends seg now none
  /-- No key is installed. -/
  | noKey {sentAt : U64} (sent : s.cookieSentAt = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (noCodec : s.cookies = none) :
      CookieOfRun s ends seg now none
  /-- What `validate` answers for SEG.SEQ-1 and SEG.ACK-1. -/
  | validated {sentAt : U64} {codec : cookie.CookieCodec} {r : Option U16}
      (sent : s.cookieSentAt = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (keyed : s.cookies = some codec)
      (validate : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok r) :
      CookieOfRun s ends seg now r

private theorem bne_false {a b : U8} (h : a = b) : (a != b) = false := by simp [h]

private theorem bne_true {a b : U8} (h : a ≠ b) : (a != b) = true := by simp [h]

/-- The effect lemma of `Tcp::cookie_of`. -/
theorem cookie_of_effect (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (seg : arrive.Seg) (now : U64)
    (r : Option U16) :
    cookie.Tcp.cookie_of mem s ends seg now = ok r ↔ CookieOfRun s ends seg now r := by
  unfold cookie.Tcp.cookie_of
  constructor
  · intro run
    cases hs : s.cookie_sent with
    | Never =>
      simp only [hs, bind_ok, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .noCookieSent ((Tcp.cookieSentAt_none_iff s).mpr hs)
    | Sent =>
      have sent : s.cookieSentAt = some s.cookie_sent_at :=
        (Tcp.cookieSentAt_some_iff s _).mpr ⟨hs, rfl⟩
      simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, lift] at run
      by_cases flags : ackOnly seg = arrive.ACK
      · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq, bind_ok] at run
        by_cases old : 120000#u64 ≤ cookieAge now s.cookie_sent_at
        · simp only [show core.num.U64.saturating_sub now s.cookie_sent_at ≥ 120000#u64 from old,
            ↓reduceIte] at run
          cases Library.ok_inj run
          exact .tooOld sent flags old
        · simp only [show ¬ (core.num.U64.saturating_sub now s.cookie_sent_at ≥ 120000#u64) from old,
            ↓reduceIte] at run
          have fresh : cookieAge now s.cookie_sent_at < 120000#u64 := by
            unfold cookieAge at old ⊢; scalar_tac
          cases keyed : s.cookies with
          | none =>
            simp only [keyed] at run
            cases Library.ok_inj run
            exact .noKey sent flags fresh keyed
          | some codec =>
            simp only [keyed] at run
            exact .validated sent flags fresh keyed run
      · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = true
          from bne_true flags, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .wrongFlags sent flags
  · intro run
    cases run with
    | noCookieSent never =>
      simp only [(Tcp.cookieSentAt_none_iff s).mp never, bind_ok, ↓reduceIte]
    | wrongFlags sent flags =>
      obtain ⟨hs, rfl⟩ := (Tcp.cookieSentAt_some_iff s _).mp sent
      simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = true
          from bne_true flags]
    | tooOld sent flags old =>
      obtain ⟨hs, rfl⟩ := (Tcp.cookieSentAt_some_iff s _).mp sent
      simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, life_eq,
        show core.num.U64.saturating_sub now s.cookie_sent_at ≥ 120000#u64 from old]
    | noKey sent flags fresh noCodec =>
      obtain ⟨hs, rfl⟩ := (Tcp.cookieSentAt_some_iff s _).mp sent
      simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, life_eq,
        show ¬ (core.num.U64.saturating_sub now s.cookie_sent_at ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, noCodec]
    | validated sent flags fresh keyed validate =>
      obtain ⟨hs, rfl⟩ := (Tcp.cookieSentAt_some_iff s _).mp sent
      simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, life_eq,
        show ¬ (core.num.U64.saturating_sub now s.cookie_sent_at ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, keyed, validate]

end TcpEffect.Cookie
