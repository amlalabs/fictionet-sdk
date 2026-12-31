import SshEngine.Window.Account

/-! # What one step does to a sound account -/

open Aeneas Aeneas.Std
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window.Account

variable {acc : Account} {c : Chan} {o : Ask} {n p : U32} {rest : List (U32 × U32)} {b d : Nat}

attribute [local grind =] put told

namespace Sound

local macro "account " h:ident : tactic => `(tactic|
  (cases $h:ident; constructor <;> first | assumption | grind [Free, List.mem_singleton, → UScalar.eq_of_val_eq]))

/-- The program reads. -/
theorem read (h : acc.Sound) (held : acc.chans n.val = some c) (less : b ≤ c.unread) :
    Sound { acc with chans := put acc.chans n.val (some { c with unread := b }) } := by
  account h

/-- The server gives the client more window, for what the program has read. -/
theorem grant (h : acc.Sound) (held : acc.chans n.val = some c) (open_ : ¬ c.closing)
    (fits : c.unread + c.left + b ≤ acc.size.val) :
    Sound { acc with
      chans := put acc.chans n.val (some { c with left := c.left + b })
      said := acc.said ++ [.octets c.peer b] } := by
  account h

/-- The server closes a channel. -/
theorem close (h : acc.Sound) (held : acc.chans n.val = some c) : (acc.closed n c).Sound := by
  unfold closed
  account h

/-- The client's data takes its octets out of the window. -/
theorem data (h : acc.Sound) (held : acc.chans n.val = some c) (ready : c.confirmed)
    (open_ : ¬ c.gone) (less : d ≤ min b c.left) :
    Sound { acc with
      chans := put acc.chans n.val
        (some { c with unread := c.unread + d, left := c.left - min b c.left })
      heard := acc.heard ++ [.octets n b] } := by
  account h

/-- The client closes a channel that the server closed too. -/
theorem leave (h : acc.Sound) (held : acc.chans n.val = some c) (ready : c.confirmed)
    (closing : c.closing) (open_ : ¬ c.gone) :
    Sound { acc with
      chans := put acc.chans n.val (some { c with gone := true })
      heard := acc.heard ++ [.ends n] } := by
  account h

/-- The server's CLOSE leaves. -/
theorem sent_close (h : acc.Sound) (held : acc.chans n.val = some c) :
    Sound { acc with chans := put acc.chans n.val (some { c with sentClose := true }) } := by
  account h

/-- The program lets go of a channel that is closed both ways. -/
theorem retire (h : acc.Sound) (held : acc.chans n.val = some c) (gone : c.gone) :
    Sound { acc with chans := put acc.chans n.val none } := by
  account h

/-- The client asks for a channel. -/
theorem take (h : acc.Sound) (chan : acc.chans n.val = none) (ask : acc.asks n.val = none)
    (free : acc.Free p) :
    Sound { acc with
      asks := put acc.asks n.val (some ⟨n, some p, false⟩), taken := acc.taken ++ [p] } := by
  account h

/-- The server refuses the client's open at once. -/
theorem deny (h : acc.Sound) (free : acc.Free p) :
    Sound { acc with said := acc.said ++ [.ends p], taken := acc.taken ++ [p] } := by
  account h

/-- The server refuses the client's open. -/
theorem refuse (h : acc.Sound) (held : acc.asks n.val = some o) (asker : o.peer = some p) :
    Sound { acc with asks := put acc.asks n.val none, said := acc.said ++ [.ends p] } := by
  account h

/-- The server takes the client's open; its confirmation waits to be sent. -/
theorem accept (h : acc.Sound) (held : acc.asks n.val = some o) (asker : o.peer = some p)
    (new : c = .fresh acc.size n p false) :
    Sound { acc with
      chans := put acc.chans n.val (some c), asks := put acc.asks n.val none
      confirms := acc.confirms ++ [(p, n)] } := by
  account h

/-- The server's confirmation leaves. -/
theorem confirm (h : acc.Sound) (first : acc.confirms = (p, n) :: rest)
    (held : acc.chans n.val = some c) :
    Sound { acc with
      chans := put acc.chans n.val (some { c with confirmed := true }), confirms := rest
      opened := acc.opened ++ [⟨n, some p, acc.size⟩] } := by
  account h

/-- The server asks for a channel; its open waits to be sent. -/
theorem ask (h : acc.Sound) (chan : acc.chans n.val = none) (ask : acc.asks n.val = none) :
    Sound { acc with
      asks := put acc.asks n.val (some ⟨n, none, false⟩), opens := acc.opens ++ [n] } := by
  account h

/-- The server's open leaves. -/
theorem ask_sent {more : List U32} (h : acc.Sound) (first : acc.opens = n :: more)
    (held : acc.asks n.val = some o) :
    Sound { acc with
      asks := put acc.asks n.val (some { o with sent := true }), opens := more
      opened := acc.opened ++ [⟨n, none, acc.size⟩] } := by
  account h

/-- The client refuses the server's open. -/
theorem fail (h : acc.Sound) (held : acc.asks n.val = some o) (ours : o.peer = none)
    (sent : o.sent) :
    Sound { acc with asks := put acc.asks n.val none, heard := acc.heard ++ [.ends n] } := by
  account h

/-- The client confirms the server's open with its number `p`. -/
theorem join (h : acc.Sound) (held : acc.asks n.val = some o) (ours : o.peer = none)
    (sent : o.sent) (free : acc.Free p)
    (new : c = .fresh acc.size n p true) :
    Sound { acc with
      chans := put acc.chans n.val (some c), asks := put acc.asks n.val none
      heard := acc.heard ++ [.joins n p], taken := acc.taken ++ [p] } := by
  account h

/-- Waiting packets are lost. -/
theorem drop {more : List U32} (h : acc.Sound) (one : rest.Sublist acc.confirms)
    (two : more.Subperm acc.opens) : Sound { acc with confirms := rest, opens := more } := by
  have subset := two.subset
  have nodup : more.Nodup := by
    obtain ⟨_, same, part⟩ := two
    exact same.nodup (part.nodup h.opens_nodup)
  account h

end Sound
end SshEngine.Window.Account
