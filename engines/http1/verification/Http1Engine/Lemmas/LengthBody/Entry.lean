module
public import Http1Engine.Lemmas.LengthBody.Frame
public import Http1Engine.Effect.Http1.StepBelow
public import Http1Engine.Effect.Http1.StepAbove
@[expose] public section

/-! # What a call of an entry point is made of

Re-exports `Run` and `Feeds` from `Http1Engine.Effect.Http1.Entry`, and bridges
`EntryBelowPost` / `EntryAbovePost` to the top-level entry decomposition theorems
`entry_below` and `entry_above`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

theorem entry_below
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C) :
    ∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
       (inst : fictionet_codec.machine.Source I
         (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
       (src src' : I) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
         (did : Nat → Bool) (items : List (fictionet_interface_byte_stream.Event B)) (ss : Nat → I),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 1).map ev = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src')) := by
  intro s s' t I inst src src' w h
  obtain ⟨d, hp⟩ := entry_below_post aR aM cB hH kK cC s s' t I inst src src' w h
  exists d.len, d.st, d.kind, d.now, d.ev, d.did, d.items, d.ss
  constructor; · exact hp.pos
  constructor; · exact hp.st0
  constructor; · exact hp.stL
  constructor; · exact hp.kind0
  constructor; · exact hp.now0
  constructor; · exact hp.steps
  constructor; · exact hp.items_eq
  constructor; · exact hp.ss0
  constructor; · exact hp.feeds
  · exact hp.src_end

theorem entry_above
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C) :
    ∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
       (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
       (src src' : J) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
         = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (cmd : Nat → Command B H)
         (did : Nat → Bool) (items : List (Command B H)) (ss : Nat → J),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 3).map cmd = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src')) := by
  intro s s' t J inst src src' w h
  obtain ⟨d, hp⟩ := entry_above_post aR aM cB hH kK cC s s' t J inst src src' w h
  exists d.len, d.st, d.kind, d.now, d.cmd, d.did, d.items, d.ss
  constructor; · exact hp.pos
  constructor; · exact hp.st0
  constructor; · exact hp.stL
  constructor; · exact hp.kind0
  constructor; · exact hp.now0
  constructor; · exact hp.steps
  constructor; · exact hp.items_eq
  constructor; · exact hp.ss0
  constructor; · exact hp.feeds
  · exact hp.src_end

end Http1EngineLengthBody
