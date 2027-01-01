import Millis
import Http1Engine.Top.PortIntake
import Http1Engine.Top.LengthBodyRfc
import Http1Engine.Lemmas.OverPipe.Schedule

/-! # HTTP/1.1 over a stream that keeps the promise

Each schedule chooses an end, an operation, a time and a command.
The theorem supplies the entire execution from the initial states.
Read (0) retries pending input first. The other operations are write (1),
application command (2), step (3) and application pull (4 or higher). A provider
read offers its optional event to the engine. A refused event can be
offered again and stays pending ahead of the next provider read. Provider
writes draw stream commands in order. Application commands, engine steps
and application event reads can run between those calls.

Each engine's run satisfies the Content-Length trace rules. The engine
runs pass through the joint states, every data event and write is readable
as octets, and the octets taken below at either end are a prefix of the
other engine's writes. -/

open Http1EnginePorts
open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams

namespace Http1EngineOverPipe

open Http1EngineLengthBody

theorem stOf_zero {S X : Type} (s : S) (l : List (Nat × X × S)) : stOf s l 0 = s := by
  cases l <;> rfl

theorem http1_over_pipe
    {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (opened : pipe.End → fictionet_core.Time)
    (config : pipe.End → Config) (server : pipe.End → Bool) (knowledge : pipe.End → K)
    (clock : pipe.End → C) (segment : pipe.End → Usize) (mk : over.Make M B)
    (makeLaw : ∀ (m : M) (first second : Slice U8) (buf : B) (m' : M),
      mk.make m first second = ok (some buf, m') →
      ∃ s, aR.as_ref buf = ok s ∧ s.val = first.val ++ second.val)
    (read : ∀ b, ∃ v, aR.as_ref b = ok v)
    (write : ∀ b, ∃ v, aM.as_mut b = ok v)
    (copy : ∀ b, ∃ v, cB.clone b = ok v)
    (heads : ∀ h, (∃ v, hH.octets h = ok v) ∧ (∃ v, hH.fields h = ok v) ∧
      ∀ i, ∃ v, hH.field h i = ok v)
    (dates : ∀ c t, ∃ v, cC.date c t = ok v)
    (knows : ∀ k,
      (∀ nm, (∃ v, kK.list_based k nm = ok v) ∧ (∃ v, kK.connection_specific k nm = ok v) ∧
        (∃ v, kK.end_to_end k nm = ok v) ∧ (∃ v, kK.trailer_allowed k nm = ok v)) ∧
      (∀ nm value, ∃ v, kK.sensitive_field k nm value = ok v) ∧
      (∀ proto, (∃ v, kK.other_default_port k proto = ok v) ∧ (∃ v, kK.honors_request k proto = ok v)) ∧
      (∀ below above, ∃ v, kK.layer_below k below above = ok v) ∧
      (∀ actual offered, ∃ v, kK.prefers k actual offered = ok v))
    (make : ∀ m a b, ∃ v, mk.make m a b = ok v)
    (T : Nat) (who : Nat → pipe.End) (act : Nat → Nat) (now : Nat → fictionet_core.Time)
    (command : Nat → Command B H)
    (p₀ : pipe.Pipe N) (o₀ : pipe.End → over.Over pipe.End B)
    (s₀ : pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE) (m₀ : M)
    (hpipe : pipe.Pipe.new N = ok p₀)
    (hover : ∀ e, over.Over.new aR cB e (segment e) = ok (o₀ e))
    (hnew : ∀ e, Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC (opened e)
      (config e) (server e)
      (knowledge e) (clock e) = ok (some (s₀ e))) :
    (∀ e : pipe.End, ∀ (N : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
         (cmd : Nat → Command B H) (did : Nat → Bool)
         (up : Nat → Option (Event B)) (down : Nat → Option (fictionet_interface_byte_stream.Command B)),
         st 0 = s₀ e →
         (∀ i < N, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.receive_stream aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
           | 4 => Http1.give_above aR aM cB hH kK cC (st i)
                    = ok (up i, st (i + 1))
           | _ => Http1.give_below aR aM cB hH kK cC (st i)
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
    ∃ (pp : Nat → pipe.Pipe N) (ov : Nat → pipe.End → over.Over pipe.End B)
      (eng : Nat → pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE) (mw : Nat → M)
      (fed : Nat → Option (fictionet_interface_byte_stream.Event B))
      (did : Nat → Bool) (up : Nat → Option (Event B)) (retry : Nat → Bool)
      (pending : Nat → pipe.End → Option (fictionet_interface_byte_stream.Event B)),
    pp 0 = p₀ ∧ ov 0 = o₀ ∧ eng 0 = s₀ ∧ mw 0 = m₀ ∧ (∀ e, pending 0 e = none) ∧
    (∀ i < T, retry i = true → act i = 0) ∧
    (∀ i < T,
      let e := who i
      let before := eng i e
      let after := eng (i + 1) e
      let delivery (ev : fictionet_interface_byte_stream.Event B) :=
        (Http1.take_below aR aM cB hH kK cC before (now i) ev = ok (.Ok (), after) ∧
          pending (i + 1) e = none) ∨
        (Http1.take_below aR aM cB hH kK cC before (now i) ev = ok (.Err ev, before) ∧
          after = before ∧ pending (i + 1) e = some ev)
      (∀ other, other ≠ e → ov (i + 1) other = ov i other ∧
        eng (i + 1) other = eng i other ∧ pending (i + 1) other = pending i other) ∧
      if retry i then
        (∃ ev, pending i e = some ev ∧ fed i = some ev ∧ delivery ev) ∧
          ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i
      else
        match act i with
        | 0 => pending i e = none ∧
            over.Over.up aR cB (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N)
            (pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N)
            pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk
            (ov i e) (pp i) (mw i) (now i) =
              ok (fed i, ov (i + 1) e, pp (i + 1), mw (i + 1)) ∧
            (match fed i with
            | none => after = before ∧ pending (i + 1) e = none
            | some ev => delivery ev)
        | 1 => over.Over.down aR cB (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N)
            (pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N)
              { FnOnceInst := { call_once := fun s _ => do
                  let (cmd, _) ← Http1.give_below aR aM cB hH kK cC s
                  ok cmd }
                call_mut := fun s _ => Http1.give_below aR aM cB hH kK cC s } (ov i e) (pp i) (now i) before =
                ok (ov (i + 1) e, pp (i + 1), after) ∧ mw (i + 1) = mw i ∧
                pending (i + 1) e = pending i e
        | 2 =>
            let read := Http1.take_above aR aM cB hH kK cC before (now i) (command i)
            (read = ok (.Ok (), after) ∨
              after = before ∧ (read = ok (.Err (.Busy (command i)), before) ∨
                ∃ needed, read = ok (.Err (.Room (command i) needed), before))) ∧
            ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
            pending (i + 1) e = pending i e
        | 3 => Http1.step aR aM cB hH kK cC before (now i) = ok (did i, after) ∧
            ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
            pending (i + 1) e = pending i e
        | _ => Http1.give_above aR aM cB hH kK cC before = ok (up i, after) ∧
            ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
            pending (i + 1) e = pending i e) ∧
    ∃ (L : pipe.End → Nat) (ix : pipe.End → Nat → Nat)
      (st : pipe.End → Nat → Http1 B H K C HEAD LINES PENDING USER WIRE)
      (kind : pipe.End → Nat → Nat) (tm : pipe.End → Nat → fictionet_core.Time)
      (ev : pipe.End → Nat → fictionet_interface_byte_stream.Event B)
      (cmd : pipe.End → Nat → Command B H) (did : pipe.End → Nat → Bool)
      (upi : pipe.End → Nat → Option (Event B))
      (down : pipe.End → Nat → Option (fictionet_interface_byte_stream.Command B)),
      (∀ e, st e 0 = eng 0 e ∧ ix e 0 = 0 ∧ ix e T = L e ∧ (∀ i < T, ix e i ≤ ix e (i + 1)) ∧
        (∀ i ≤ T, st e (ix e i) = eng i e) ∧
        (∀ i < T, who i = e →
          (((retry i = true ∨ act i = 0) ∧ ∃ ev, fed i = some ev ∧
              Http1.take_below aR aM cB hH kK cC (eng i e) (now i) ev =
                ok (.Err ev, eng i e)) ∨
            (retry i = false ∧ act i = 2 ∧ ∃ refused,
              Http1.take_above aR aM cB hH kK cC (eng i e) (now i) (command i) =
                ok (.Err refused, eng i e))) →
          ix e (i + 1) = ix e i) ∧
        (∀ j < L e, match kind e j with
          | 0 => rules.Http1.time aR aM cB hH kK cC (st e j) (tm e j) = ok (st e (j + 1))
          | 1 => rules.Http1.room_below aR aM cB hH kK cC (st e j) = ok true ∧
                 rules.Http1.receive_stream aR aM cB hH kK cC (st e j) (ev e j) = ok (st e (j + 1))
          | 2 => rules.Http1.advance aR aM cB hH kK cC (st e j) = ok (did e j, st e (j + 1))
          | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st e j) = ok true ∧
                 rules.Http1.command aR aM cB hH kK cC (st e j) (cmd e j) = ok (st e (j + 1))
          | 4 => Http1.give_above aR aM cB hH kK cC (st e j)
                   = ok (upi e j, st e (j + 1))
          | _ => Http1.give_below aR aM cB hH kK cC (st e j)
                   = ok (down e j, st e (j + 1))) ∧
        (∀ j < L e, kind e j = 1 → ∀ sp, ev e j = .Data sp →
          ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s) ∧
        (∀ j < L e, kind e j = 5 → ∀ sp, down e j = some (.Write sp) →
          ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s)) ∧
      ∀ e e', e ≠ e' →
        ((List.range (L e)).flatMap fun j =>
          if kind e j = 1 then
            match ev e j with
            | .Data sp =>
              match (fictionet_core.byte_stream.octets.Octets.bytes aR sp).match with
              | .ok s => s.val
              | _ => []
            | _ => []
          else []) <+:
        ((List.range (L e')).flatMap fun j =>
          if kind e' j = 5 then
            match down e' j with
            | some (.Write sp) =>
              match (fictionet_core.byte_stream.octets.Octets.bytes aR sp).match with
              | .ok s => s.val
              | _ => []
            | _ => []
          else []) := by
  refine ⟨fun e => length_body_rfc aR aM cB hH kK cC (opened e) (config e) (server e)
    (knowledge e) (clock e) (s₀ e) (hnew e), ?_⟩
  have ops : Http1EngineReturns.Supplied aR aM cB hH kK cC := {
    read, write, clone := copy, head := heads, date := dates, knowledge := knows }
  let start : State B (Http1 B H K C HEAD LINES PENDING USER WIRE) M N :=
    { pp := p₀, ov := o₀, eng := s₀, mw := m₀, pending := fun _ => none }
  have ready : Ready aR aM cB hH kK cC start :=
    ⟨⟨p₀, [], hpipe, .start⟩, fun e => ⟨config e, opened e, [], .start (hnew e)⟩⟩
  obtain ⟨trace, init, ran⟩ :=
    schedule aR aM cB hH kK cC mk ops makeLaw make who act now command start ready
  let pp := fun i => (trace i).pp
  let ov := fun i => (trace i).ov
  let eng := fun i => (trace i).eng
  let mw := fun i => (trace i).mw
  let pending := fun i => (trace i).pending
  let retry := fun i => (trace (i+1)).retry
  let fed := fun i => (trace (i+1)).fed
  let did := fun i => (trace (i+1)).did
  let up := fun i => (trace (i+1)).up
  have hstart : ∀ e, pending 0 e = none := by simp [pending, init, start]
  have pipeStart : pipe.Pipe.new N = ok (pp 0) := by simpa only [pp,init] using hpipe
  have ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none := by
    intro e
    simp only [ov, init]
    exact over_new_post aR cB e (segment e) (o₀ e) (hover e)
  have steps : ∀ i < T,
      JStep aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up retry pending i :=
    fun i _ => (ran i).2
  refine Exists.intro pp <| Exists.intro ov <| Exists.intro eng <| Exists.intro mw <|
    Exists.intro fed <| Exists.intro did <| Exists.intro up <| Exists.intro retry <|
    Exists.intro pending ?_
  refine ⟨congrArg State.pp init, congrArg State.ov init, congrArg State.eng init, ?_⟩
  refine ⟨congrArg State.mw init, hstart, fun i _ => (ran i).1, ?_⟩
  constructor
  · intro i hi
    have call := steps i hi
    refine ⟨call.1, ?_⟩
    have made := call.2
    by_cases again : retry i = true
    · simpa only [again, ↓reduceIte, Delivery] using made
    · simp only [again] at made ⊢
      generalize act i = action at made ⊢
      match action with
      | 0 =>
        refine ⟨made.1, made.2.1, ?_⟩
        cases hfed : fed i <;> simpa only [Feed, Delivery, hfed] using made.2.2
      | 1 => exact made
      | 2 =>
        refine ⟨?_, made.2⟩
        rcases made.1 with taken | ⟨same, rejected, refused⟩
        · exact Or.inl taken
        refine Or.inr ⟨same, ?_⟩
        rcases (Http1EnginePortIntake.take_above_refused aR aM cB hH kK cC refused).2 with rfl | ⟨n,rfl⟩
        · exact .inl refused
        · exact .inr ⟨n,refused⟩
      | 3 => exact made
      | _ + 4 => exact made
  obtain ⟨r, hop⟩ :=
    over_pipe aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up retry pending
      pipeStart makeLaw ho hstart steps
  let lr : pipe.End → List (Step B H K C HEAD LINES PENDING USER WIRE) := fun e =>
    match e with
    | .A => r.lA
    | .B => r.lB
  let lx : pipe.End → Nat → Nat := fun e =>
    match e with
    | .A => r.ixA
    | .B => r.ixB
  let refused := Refused aR aM cB hH kK cC eng who act now fed command retry
  have hE : ∀ e, EndInv aR aM cB hH kK cC ov eng pending refused T e r.log (lr e) (lx e) := by
    intro e; cases e
    · exact hop.invA
    · exact hop.invB
  let d0 : pipe.End → Step B H K C HEAD LINES PENDING USER WIRE := fun e =>
    (0, { now := Machines.moment 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := none }, eng 0 e)
  have hup : ∀ e, ((List.range (lr e).length).flatMap fun j =>
      if (nth (d0 e) (lr e) j).1 = 1 then dataOct aR (nth (d0 e) (lr e) j).2.1.ev else []) =
      upOf aR (lr e) := fun e =>
    range_flatMap (d0 e) (fun x => if x.1 = 1 then dataOct aR x.2.1.ev else []) (lr e)
  have hdown : ∀ e, ((List.range (lr e).length).flatMap fun j =>
      if (nth (d0 e) (lr e) j).1 = 5 then writeOct aR (nth (d0 e) (lr e) j).2.1.down else []) =
      downOf aR (lr e) := fun e =>
    range_flatMap (d0 e) (fun x => if x.1 = 5 then writeOct aR x.2.1.down else []) (lr e)
  refine Exists.intro (fun e => (lr e).length) <| Exists.intro lx <|
    Exists.intro (fun e => stOf (eng 0 e) (lr e)) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).1) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.now) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.ev) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.cmd) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.did) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.up) <|
    Exists.intro (fun e j => (nth (d0 e) (lr e) j).2.1.down) ?_
  constructor
  · intro e
    have hal := (hE e).aligned
    obtain ⟨hsteps, -⟩ := hal.run.steps (d0 e)
    constructor; · exact stOf_zero _ _
    constructor; · exact hal.at0
    constructor; · exact hal.atI
    constructor; · exact hal.mono
    constructor; · exact hal.pass
    constructor; · exact fun i hi owner rejected => hal.stays i hi ⟨owner, rejected⟩
    constructor; · exact fun j hj => hsteps j hj
    constructor; · exact fun j hj hk sp hsp => (hE e).dreads _ (mem_nth _ _ _ hj) hk sp hsp
    · exact fun j hj hk sp hsp => (hE e).wreads _ (mem_nth _ _ _ hj) hk sp hsp
  · intro e e' hne
    have key : upOf aR (lr e) <+: downOf aR (lr e') := by
      cases e <;> cases e'
      · exact absurd rfl hne
      · exact hop.ab
      · exact hop.ba
      · exact absurd rfl hne
    rw [← hup e, ← hdown e'] at key
    exact key

end Http1EngineOverPipe

#print axioms Http1EngineOverPipe.http1_over_pipe
