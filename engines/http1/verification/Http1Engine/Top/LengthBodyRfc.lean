import Http1Engine.Lemmas.LengthBody.Run
import Http1Engine.Lemmas.LengthBody.Entry

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody


theorem length_body_rfc
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (config : Config) (server : Bool) (knowledge : K) (clock : C)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server knowledge clock
      = ok (some s0)) :
    (∀ (N : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
       (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
       (cmd : Nat → Command B H) (did : Nat → Bool)
       (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B)),
       st 0 = s0 →
       (∀ i < N, match kind i with
         | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
         | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
         | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
         | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
         | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (st i)
                  = ok (up i, st (i + 1))
         | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC (st i)
                  = ok (down i, st (i + 1))) →
       ∀ (i0 : Nat) (m len : U64), i0 < N → kind i0 ≠ 4 →
         ((Event.RequestHead m ∈
              ((List.range ((st (i0 + 1)).user.len.val - (st i0).user.len.val)).filterMap fun j =>
                match (st (i0 + 1)).user.slots.val[
                    if (st i0).user.head.val + ((st i0).user.len.val + j) < USER.val
                    then (st i0).user.head.val + ((st i0).user.len.val + j)
                    else (st i0).user.head.val + ((st i0).user.len.val + j) - USER.val]? with
                | some (some e) => some e
                | _ => none) ∧
            ∃ h, Http1.request aR aM cB hH kK cC (st (i0 + 1)) = ok h ∧
              h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len) ∨
          (∃ status effective, Event.ResponseHead m status effective ∈
              ((List.range ((st (i0 + 1)).user.len.val - (st i0).user.len.val)).filterMap fun j =>
                match (st (i0 + 1)).user.slots.val[
                    if (st i0).user.head.val + ((st i0).user.len.val + j) < USER.val
                    then (st i0).user.head.val + ((st i0).user.len.val + j)
                    else (st i0).user.head.val + ((st i0).user.len.val + j) - USER.val]? with
                | some (some e) => some e
                | _ => none) ∧
            ∃ h, Http1.response aR aM cB hH kK cC (st (i0 + 1)) = ok h ∧
              h.kind = fictionet_proto_http1.http1.head.BodyKind.Length len)) →
         Http1Spec.LengthBodyTraceOk len.val
           ((List.range N).foldl
             (fun (acc : List Http1Spec.LengthBodyEvent × Nat) (i : Nat) =>
               let made : List (Event B) :=
                 if kind i = 4 then [] else
                 (List.range ((st (i + 1)).user.len.val - (st i).user.len.val)).filterMap fun j =>
                   match (st (i + 1)).user.slots.val[
                       if (st i).user.head.val + ((st i).user.len.val + j) < USER.val
                       then (st i).user.head.val + ((st i).user.len.val + j)
                       else (st i).user.head.val + ((st i).user.len.val + j) - USER.val]? with
                   | some (some e) => some e
                   | _ => none
               let read : Event B → List Http1Spec.LengthBodyEvent := fun e =>
                 match e with
                 | Event.Content number bytes =>
                   if number = m then
                     match (fictionet_core.byte_stream.octets.Octets.len aR bytes).match with
                     | .ok k => [Http1Spec.LengthBodyEvent.octets k.val]
                     | _ => []
                   else []
                 | Event.EndMessage number _ =>
                   if number = m then [Http1Spec.LengthBodyEvent.complete] else []
                 | Event.Error number Error.Incomplete =>
                   if number = m then [Http1Spec.LengthBodyEvent.incomplete] else []
                 | _ => []
               let reading : Http1 B H K C HEAD LINES PENDING USER WIRE → Bool := fun s =>
                 match s.read with
                 | Read.Body rd => decide (rd.number = m)
                 | _ => false
               let party : List Http1Spec.LengthBodyEvent :=
                 if kind i = 2 then
                   match (st i).read with
                   | Read.Body rd =>
                     if rd.number = m then
                       if (st i).reading.settled = false ∧ (st (i + 1)).reading.settled = true then
                         [Http1Spec.LengthBodyEvent.senderClosed]
                       else
                         match (st i).connection.live, (st i).below,
                             (rules.Http1.own_work aR aM cB hH kK cC (st i)).match with
                         | true, Below.Open, .ok (some rules.Own.Timeout) =>
                           [Http1Spec.LengthBodyEvent.timedOut]
                         | true, Below.Ended _, .ok (some rules.Own.Timeout) =>
                           [Http1Spec.LengthBodyEvent.timedOut]
                         | _, _, _ => []
                     else []
                   | _ => []
                 else []
               let closes : List Http1Spec.LengthBodyEvent :=
                 if kind i = 5 then
                   match down i with
                   | some fictionet_interface_byte_stream.Command.FinishWrite =>
                     [Http1Spec.LengthBodyEvent.close]
                   | some fictionet_interface_byte_stream.Command.Close =>
                     [Http1Spec.LengthBodyEvent.close]
                   | _ => []
                 else []
               match acc.2 with
               | 0 =>
                 if i = i0 then
                   (Http1Spec.LengthBodyEvent.declared len.val ::
                       ((made.dropWhile fun e =>
                           match e with
                           | Event.RequestHead number => !decide (number = m)
                           | Event.ResponseHead number _ _ => !decide (number = m)
                           | _ => true).drop 1).flatMap read,
                     if reading (st (i + 1)) then 1 else 2)
                 else acc
               | 1 =>
                 (acc.1 ++ party ++ made.flatMap read ++ closes,
                   if reading (st (i + 1)) then 1 else 2)
               | 2 =>
                 match closes with
                 | [] => acc
                 | _ => (acc.1 ++ [Http1Spec.LengthBodyEvent.close], 3)
               | _ => acc)
             ([], 0)).1) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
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
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) ∧
    (∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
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
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src'))) := by
  refine ⟨?_, entry_below aR aM cB hH kK cC, entry_above aR aM cB hH kK cC⟩
  intro N st kind now ev cmd did up down h0 hrun i0 m len hi0 hk4 hocc
  have hk' : ∀ i < N, RunStep aR aM cB hH kK cC st kind now ev cmd did up down i := hrun
  have hmade : made st kind i0 = madeOf (st i0).user (st (i0 + 1)).user := by
    unfold made; simp only [hk4, ↓reduceIte]; rfl
  have := run_trace_ok aR aM cB hH kK cC config server knowledge clock s0 hnew N h0 hk' i0 m len
    hi0 hk4 (by rw [hmade]; exact hocc)
  exact this

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.length_body_rfc
