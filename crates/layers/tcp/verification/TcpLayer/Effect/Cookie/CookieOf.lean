import FictionetLayerTcp.Groups.cookie_Tcp_cookie_of
import TcpLayer.Effect.Cookie.Constants
import TcpLayer.Effect.Arrive.Constants

/-! # `Tcp::cookie_of`, the one place proofs read it

`cookie_of` answers the peer MSS and ISN a segment confirms when it is the
`<ACK>` of a cookie `<SYN,ACK>`: only after a cookie has been sent
(`cookie_sent_at`), only for a segment whose SYN, ACK and RST bits are ACK
alone (`ackOnly`), only while the last cookie is under 120 s old, and only
with a key. Then it asks `validate` whether SEG.ACK-1 is the token of the
pair and SEG.SEQ-1, the ISN of an ACK (`validated`); failing that, whether it
is the token with SEG.SEQ, the ISN of a window probe (`probed`, Linux's
`tcp_xmit_probe_skb` sends at SND.UNA-1); failing both, no cookie
(`invalid`).

`cookie_of_effect` states a run as `CookieOfRun` (`noCookieSent`,
`wrongFlags`, `tooOld`, `noKey`, `validated`, `probed`, `invalid`). It is the only proof that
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
    Option (U16 × U32) → Prop
  /-- No cookie has been sent under this key. -/
  | noCookieSent (never : s.cookie_sent_at = none) :
      CookieOfRun s ends seg now none
  /-- The segment is not a bare ACK (SYN or RST set, or ACK clear). -/
  | wrongFlags {sentAt : U64} (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg ≠ arrive.ACK) :
      CookieOfRun s ends seg now none
  /-- The last cookie was sent 120 s or more ago. -/
  | tooOld {sentAt : U64} (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (old : 120000#u64 ≤ cookieAge now sentAt) :
      CookieOfRun s ends seg now none
  /-- No key is installed. -/
  | noKey {sentAt : U64} (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (noCodec : s.cookies = none) :
      CookieOfRun s ends seg now none
  /-- SEG.ACK-1 is the token of the pair with ISN SEG.SEQ-1 (an ACK). -/
  | validated {sentAt : U64} {codec : cookie.CookieCodec} {mss : U16}
      (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (keyed : s.cookies = some codec)
      (validate : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss)) :
      CookieOfRun s ends seg now (some (mss, core.num.U32.wrapping_sub seg.seq 1#u32))
  /-- Not with ISN SEG.SEQ-1, but with ISN SEG.SEQ (a window probe). -/
  | probed {sentAt : U64} {codec : cookie.CookieCodec} {mss : U16}
      (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (keyed : s.cookies = some codec)
      (validate : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok none)
      (validateProbe : cookie.CookieCodec.validate codec ends seg.seq
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss)) :
      CookieOfRun s ends seg now (some (mss, seg.seq))
  /-- SEG.ACK-1 is the token with neither ISN. -/
  | invalid {sentAt : U64} {codec : cookie.CookieCodec}
      (sent : s.cookie_sent_at = some sentAt)
      (flags : ackOnly seg = arrive.ACK) (fresh : cookieAge now sentAt < 120000#u64)
      (keyed : s.cookies = some codec)
      (validate : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok none)
      (validateProbe : cookie.CookieCodec.validate codec ends seg.seq
        (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok none) :
      CookieOfRun s ends seg now none

private theorem bne_false {a b : U8} (h : a = b) : (a != b) = false := by simp [h]

private theorem bne_true {a b : U8} (h : a ≠ b) : (a != b) = true := by simp [h]

/-- The effect lemma of `Tcp::cookie_of`. -/
theorem cookie_of_effect (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (seg : arrive.Seg) (now : U64)
    (r : Option (U16 × U32)) :
    cookie.Tcp.cookie_of mem s ends seg now = ok r ↔ CookieOfRun s ends seg now r := by
  unfold cookie.Tcp.cookie_of
  constructor
  · intro run
    cases sent : s.cookie_sent_at with
    | none =>
      simp only [sent] at run
      cases Library.ok_inj run
      exact .noCookieSent sent
    | some sentAt =>
      simp only [sent, lift, bind_ok] at run
      by_cases flags : ackOnly seg = arrive.ACK
      · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq, bind_ok] at run
        by_cases old : 120000#u64 ≤ cookieAge now sentAt
        · simp only [show core.num.U64.saturating_sub now sentAt ≥ 120000#u64 from old,
            ↓reduceIte] at run
          cases Library.ok_inj run
          exact .tooOld sent flags old
        · simp only [show ¬ (core.num.U64.saturating_sub now sentAt ≥ 120000#u64) from old,
            ↓reduceIte] at run
          have fresh : cookieAge now sentAt < 120000#u64 := by
            unfold cookieAge at old ⊢; scalar_tac
          cases keyed : s.cookies with
          | none =>
            simp only [keyed] at run
            cases Library.ok_inj run
            exact .noKey sent flags fresh keyed
          | some codec =>
            simp only [keyed] at run
            obtain ⟨o, validate, run⟩ := Library.bind_ok_inv run
            cases o with
            | some mss =>
              cases Library.ok_inj run
              exact .validated sent flags fresh keyed validate
            | none =>
              obtain ⟨o1, validateProbe, run⟩ := Library.bind_ok_inv run
              cases o1 with
              | some mss =>
                cases Library.ok_inj run
                exact .probed sent flags fresh keyed validate validateProbe
              | none =>
                cases Library.ok_inj run
                exact .invalid sent flags fresh keyed validate validateProbe
      · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = true
          from bne_true flags, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .wrongFlags sent flags
  · intro run
    cases run with
    | noCookieSent never => simp only [never]
    | wrongFlags sent flags =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = true
          from bne_true flags, ↓reduceIte]
    | @tooOld sentAt sent flags old =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq,
        show core.num.U64.saturating_sub now sentAt ≥ 120000#u64 from old]
    | @noKey sentAt sent flags fresh noCodec =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq,
        show ¬ (core.num.U64.saturating_sub now sentAt ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, noCodec]
    | @validated sentAt codec mss sent flags fresh keyed validate =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq,
        show ¬ (core.num.U64.saturating_sub now sentAt ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, keyed, validate]
    | @probed sentAt codec mss sent flags fresh keyed validate validateProbe =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq,
        show ¬ (core.num.U64.saturating_sub now sentAt ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, keyed, validate, validateProbe]
    | @invalid sentAt codec sent flags fresh keyed validate validateProbe =>
      simp only [sent, lift, bind_ok,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) != arrive.ACK) = false
          from bne_false flags, Bool.false_eq_true, ↓reduceIte, life_eq,
        show ¬ (core.num.U64.saturating_sub now sentAt ≥ 120000#u64) from by
          unfold cookieAge at fresh; scalar_tac, keyed, validate, validateProbe]

end TcpEffect.Cookie
