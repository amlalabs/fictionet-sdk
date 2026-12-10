import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Scoreboard
import StorageLaws
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Assembly.Phase3Close

/-! # `ConfirmQuiet` read on the host a call starts from

`take_general` runs `open_cookie_listener` on the host its clock step and the
found row's tick left. Neither changes the host's cookie codec, so whether the
hook can seat is read on the host the call starts from (`of_cookies`,
`after_tick`), where the relation names the key.

`confirm_quiet` closes `ConfirmQuiet s row sg` at a call site: from a fact
there that the row is not in LISTEN (RFC 4987 §3.6: only a LISTEN row seats a
cookie connection), else from the relation with no key (`cookie_none`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieQuiet

variable {M Bf Rn Rw Ow : Type}

/-- `ConfirmQuiet` reads only the host's codec of the host. -/
theorem ConfirmQuiet.of_cookies {s S : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (same : S.cookies = s.cookies) (quiet : ConfirmQuiet s row sg) : ConfirmQuiet S row sg := by
  rcases quiet with key | state | bits
  · exact Or.inl (same.trans key)
  · exact Or.inr (Or.inl state)
  · exact Or.inr (Or.inr bits)

/-- `ConfirmQuiet` of the host a call starts from holds on the host its clock
step and the row's tick left. -/
theorem ConfirmQuiet.after_tick (mem : memory.Memory M Bf Rn Rw Ow)
    {s s1 s2 : Tcp M Bf Rn Rw Ow} {now eff : U64} {at_ : Usize} {b : Bool}
    {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (b, s2))
    (quiet : ConfirmQuiet s row sg) : ConfirmQuiet s2 row sg :=
  quiet.of_cookies ((TcpLayerCookie.tick_row_for_take_cookies mem tick).trans
    (TcpLayerCookie.step_clock_cookies mem clock))

/-- The slot `row_mut` hands out reads as the same row. -/
theorem row_of_row_mut {mem : memory.Memory M Bf Rn Rw Ow}
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
  obtain ⟨opt, back', read, write⟩ := lawful.1 s.rows at_
  rw [selected] at write
  simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read

/-- A row with a four-tuple is not in LISTEN. -/
theorem notListen_of_fourTuple {st : conn.State} (h : TcpLayerTopInv.HasFourTuple st) :
    st ≠ .Listen := by
  intro same; rw [same] at h; exact h

/-- An open data state is not LISTEN. -/
theorem notListen_of_open {st : conn.State} (h : TcpLayerTopAssembly.IsOpenDataState st) :
    st ≠ .Listen := by
  intro same; rw [same] at h; exact h

/-- A closing state is not LISTEN. -/
theorem notListen_of_closing {st : conn.State} (h : TcpLayerTopAssembly.IsClosingState st) :
    st ≠ .Listen := by
  intro same; rw [same] at h; exact h

end TcpLayerCookieQuiet

/-- Closes `ConfirmQuiet s row sg`: from a hypothesis that pins the row's
state to one that is not LISTEN, else from the relation with no key. -/
macro "confirm_quiet" : tactic => `(tactic| first
  | assumption
  | exact TcpLayerCookieQuiet.quiet_of_state (TcpLayerCookieQuiet.notListen_of_fourTuple (by assumption))
  | exact TcpLayerCookieQuiet.quiet_of_state (TcpLayerCookieQuiet.notListen_of_open (by assumption))
  | exact TcpLayerCookieQuiet.quiet_of_state (TcpLayerCookieQuiet.notListen_of_closing (by assumption))
  | exact TcpLayerCookieQuiet.quiet_of_state (by
      intro listening
      try simp only [fictionet_layer_tcp.conn.Conn.state] at *
      first
        | contradiction
        | (rw [listening] at *; contradiction)
        | (simp only [listening] at *; contradiction))
  | exact TcpLayerCookieQuiet.quiet_of_no_key (by cookie_none))
