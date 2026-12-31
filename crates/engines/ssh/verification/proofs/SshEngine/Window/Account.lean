import SshEngine.Window.Turns

/-! # The server's channels against what was sent and processed

An account holds what matters of the server's tables, and the turns that both
sides took so far: the client's as far as the server has processed them, the
server's as soon as they wait to be sent. `Sound` ties the two together. -/

open Aeneas Aeneas.Std
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

/-- A channel: its numbers, the size of its storage, the octets that wait there,
the window it counts, and how far it is opened and closed. `local_` when the
server asked for it, `gone` when the client closed it. -/
structure Chan where
  id : U32
  peer : U32
  room : Nat
  unread : Nat
  left : Nat
  local_ : Bool
  confirmed : Bool
  closing : Bool
  sentClose : Bool
  gone : Bool

/-- A channel that just opened, on the open of the server (`ours`) or of the client. -/
@[simp, grind =] def Chan.fresh (size : U32) (id peer : U32) (ours : Bool) : Chan where
  id
  peer
  room := size.val
  unread := 0
  left := size.val
  local_ := ours
  confirmed := ours
  closing := false
  sentClose := false
  gone := false

/-- An open that waits for its answer; `peer` is the client's number, when the
client asked. -/
structure Ask where
  id : U32
  peer : Option U32
  sent : Bool

/-- A packet of the server that opens number `id`; `peer` when it confirms the
client's open. -/
structure Opened where
  id : U32
  peer : Option U32
  window : U32

/-- How often `opened` opens number `n`. -/
def times (n : U32) (opened : List Opened) : Nat := opened.countP (·.id = n)

/-- The newest opening of number `n`. -/
def newest (n : U32) (opened : List Opened) : Option Opened :=
  (opened.filter (·.id = n)).getLast?

@[grind =] theorem times_one {n : U32} {opened : List Opened} {o : Opened} :
    times n (opened ++ [o]) = times n opened + if o.id = n then 1 else 0 := by
  grind [times]

@[grind =] theorem newest_one {n : U32} {opened : List Opened} {o : Opened} :
    newest n (opened ++ [o]) = if o.id = n then some o else newest n opened := by
  grind [newest]

structure Account where
  size : U32
  chans : Nat → Option Chan
  asks : Nat → Option Ask
  /-- What the server says about the client's numbers, sent or waiting. -/
  said : List Turn
  /-- The openings that the server has sent. -/
  opened : List Opened
  /-- What the client said about the server's numbers, as far as processed. -/
  heard : List Turn
  /-- The numbers that the client opened, as far as processed. -/
  taken : List U32
  /-- Waiting confirmations: the client's number and the server's. -/
  confirms : List (U32 × U32)
  /-- The numbers of the server's own opens that wait to be sent. -/
  opens : List U32

/-- The table with `item` at place `k`. -/
def put {T : Type} (table : Nat → Option T) (k : Nat) (item : Option T) : Nat → Option T :=
  fun j => if j = k then item else table j

namespace Account

variable (acc : Account)

/-- The client may use number `n`: it was told of it, and has not ended it. -/
def told (n : U32) : Bool :=
  (acc.chans n.val).any (fun c => c.confirmed && !c.gone) ||
  (acc.asks n.val).any (fun o => o.peer.isNone && o.sent)

theorem of_told {acc : Account} {n : U32} (h : acc.told n) :
    (∃ c, acc.chans n.val = some c ∧ c.confirmed ∧ ¬ c.gone) ∨
      ∃ o, acc.asks n.val = some o ∧ o.peer = none ∧ o.sent := by
  simpa [told, Option.any_eq_true] using h

/-- The server closes channel `n`, once. -/
def closed (n : U32) (c : Chan) : Account :=
  { acc with
    chans := put acc.chans n.val (some { c with closing := true })
    said := acc.said ++ if c.closing then [] else [.ends c.peer] }

/-- No channel or open belongs to the client's number `p`. -/
structure Free (p : U32) : Prop where
  chans : ∀ k c, acc.chans k = some c → c.peer = p → c.sentClose ∧ c.gone
  asks : ∀ k o, acc.asks k = some o → o.peer ≠ some p

structure Sound : Prop where
  chan_id : ∀ k c, acc.chans k = some c → c.id.val = k
  ask_id : ∀ k o, acc.asks k = some o → o.id.val = k
  apart : ∀ k, acc.chans k = none ∨ acc.asks k = none
  gone : ∀ k c, acc.chans k = some c → c.gone → c.closing ∧ c.confirmed
  /-- The storage is as large as the window, and there is room in it for all
  that the client may send. -/
  stored : ∀ k c, acc.chans k = some c → c.room = acc.size.val ∧ c.unread + c.left ≤ acc.size.val
  /-- The client was given no more than the channel counts. -/
  fair : ∀ k c, acc.chans k = some c → ¬ c.gone →
    acc.size.val + allowed c.peer (acc.taken.count c.peer - 1) acc.said ≤
      c.left + if c.confirmed then spent c.id acc.heard else 0
  /-- The server opens a number again only after the client has ended it. -/
  count : ∀ n, times n acc.opened = ended n acc.heard + (acc.told n).toNat
  recorded : ∀ n c, acc.chans n.val = some c → c.confirmed → ¬ c.gone →
    newest n acc.opened = some ⟨n, if c.local_ then none else some c.peer, acc.size⟩
  asked : ∀ n o, acc.asks n.val = some o → o.peer = none → o.sent →
    newest n acc.opened = some ⟨n, none, acc.size⟩
  joined : ∀ n p, Joins n p acc.heard →
    (acc.chans n.val).any fun c => c.local_ && c.confirmed && !c.gone && c.peer = p
  /-- The client's number belongs to one place at a time. -/
  one_chan : ∀ j k c d, acc.chans j = some c → acc.chans k = some d → c.peer = d.peer →
    ¬ (c.sentClose ∧ c.gone) → ¬ (d.sentClose ∧ d.gone) → j = k
  one_ask : ∀ j k o u p, acc.asks j = some o → acc.asks k = some u →
    o.peer = some p → u.peer = some p → j = k
  one_kind : ∀ j k c o, acc.chans j = some c → acc.asks k = some o → o.peer = some c.peer →
    c.sentClose ∧ c.gone
  /-- The server ends each use of the client's number once, when it closes the
  channel or refuses the open. -/
  ends : ∀ p, ended p acc.said ≤ acc.taken.count p
  owed_chan : ∀ k c, acc.chans k = some c → ¬ c.closing → ended c.peer acc.said < acc.taken.count c.peer
  owed_ask : ∀ k o p, acc.asks k = some o → o.peer = some p → ended p acc.said < acc.taken.count p
  paid : ∀ p k, acc.taken.count p ≤ k → allowed p k acc.said = 0
  waiting : ∀ k o p, acc.asks k = some o → o.peer = some p →
    allowed p (acc.taken.count p - 1) acc.said = 0
  confirms_nodup : (acc.confirms.map Prod.snd).Nodup
  confirms_for : ∀ p n, (p, n) ∈ acc.confirms →
    (acc.chans n.val).any fun c => c.peer = p && !c.local_ && !c.confirmed
  opens_nodup : acc.opens.Nodup
  opens_for : ∀ n, n ∈ acc.opens →
    (acc.asks n.val).any fun o => o.peer.isNone && !o.sent

end Account
end SshEngine.Window
