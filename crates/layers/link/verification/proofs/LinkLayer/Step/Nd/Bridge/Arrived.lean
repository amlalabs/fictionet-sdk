import LinkLayer.Lemmas.Nd.Bridge.Base.ClockConst
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Top.Deps.CallStart

/-! # An arrival: what its frame did after the start of the call gives what the whole call did -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s s' : lm.State} {q q1 q' : _root_.Link.Calls.State} {now now1 : U64}
  {below : fictionet_interface_frames.Wire (Slice U8)}
  {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
  {es1 es : List _root_.Link.Calls.Ev}

theorem arrived (start : CallStart c s q now1 q1 es1)
    (clock : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (run : lm.takes.arrive s now below = ok (a, s')) (cases : a = .Done ∨ ∃ x, a = .Up x)
    (runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q')
    (above : es.flatMap (_root_.Link.Calls.rfc c).above = []) (down : es.flatMap (_root_.Link.Calls.rfc c).down = [])
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)
    (returned : StateInv c s' q') (record : ArriveArpRecord c s q s' q')
    (timely : q1.nd.missedDeadline = false → ¬ Late c q1.nd now1.val →
      q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd now1.val)
    (took : (es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
         es.flatMap (_root_.Link.Calls.rfc c).up = (match (generalizing := false) a with | .Up x => [readToIp x] | _ => [])) ∨
        (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
         s'.owed_len.val = 8 ∧ q'.Asks (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
         (_root_.Link.Calls.rfc c).controlOnly [] (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
         es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧ es.flatMap (_root_.Link.Calls.rfc c).up = []))
    (typed : (∃ f kind data, _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) ∧
        f.payload = .typed kind data) ∨ ∀ e ∈ es, LinkLayerArp.PlainFrame e)
    (places : PlacesForHeard (AbsentAfter c q1) es) :
    ArriveDispatchTopSpecPost c s q now below a s' (es1 ++ es) q' := by
  have stays : s'.now.val = now1.val := by
    rw [← returned.clock_eq, runs_clock_const runs times (by rw [start.arp])]
  exact
    { run, cases
      runs := LinkLayerState.runs_append start.runs runs
      above_nil := by rw [List.flatMap_append, start.above_nil, above]; rfl
      down_nil := by rw [List.flatMap_append, start.down_nil, down]; rfl
      time_ok := fun e member => by
        rw [← clock]
        exact (List.mem_append.mp member).elim (fun first => .inr (start.silent e first).time_eq) (times e)
      inv := returned
      places := places.after start.runs start.keeps
      arp_record := record
      now_eq := stays.trans clock
      clean := fun settled => by
        rw [← clock] at settled ⊢
        have clean := start.clean settled
        obtain ⟨unmissed, onTime⟩ := timely clean.1 clean.2.1
        exact (LinkLayerTop.cleanAt_of_not_overdue returned stays.le unmissed onTime).settled
      puts := by rw [stays]; exact start.puts.append es
      below_eq := by
        rw [List.flatMap_append, List.flatMap_append, start.below_nil, start.up_nil]; exact took
      typed := typed.imp_right fun tail e member => (List.mem_append.mp member).elim
        (fun first => plainFrame_of_silent (start.silent e first).below_nil (start.silent e first).down_nil) (tail e) }

/-- A frame of which the link only takes note, or which it hands up: one event that changes nothing. -/
theorem arrived_by_station {e : _root_.Link.Calls.Ev} (inv : StateInv c s q) (start : CallStart c s q now1 q1 es1)
    (clock : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (run : lm.takes.arrive s now below = ok (a, { s with now := now1 })) (cases : a = .Done ∨ ∃ x, a = .Up x)
    (step : _root_.Link.Calls.Step c q1 e q1) (above : (_root_.Link.Calls.rfc c).above e = [])
    (down : (_root_.Link.Calls.rfc c).down e = []) (untimed : (_root_.Link.Calls.rfc c).time e = none)
    (took : (_root_.Link.Calls.rfc c).below e = [.frame (below.bytes.val.map _root_.Link.ofWire)])
    (up : (_root_.Link.Calls.rfc c).up e = (match (generalizing := false) a with | .Up x => [readToIp x] | _ => []))
    (typed : (∃ f kind data, _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) ∧
        f.payload = .typed kind data) ∨ ∀ e' ∈ [e], LinkLayerArp.PlainFrame e' := by
      exact .inr (by simp [LinkLayerArp.PlainFrame])) :
    ArriveDispatchTopSpecPost c s q now below a { s with now := now1 } (es1 ++ [e]) q1 :=
  arrived start clock run cases (runs_single step) (by simp [above]) (by simp [down]) (by simp [untimed]) start.inv
    (.of_rows inv start.inv rfl (by rw [start.arp]) (by rw [start.arp]))
    (fun unmissed onTime => ⟨unmissed, onTime⟩) (.inl ⟨by simp [took], by simpa using up⟩) typed
    (.inl (by simpa using keeps_of_below took))

end LinkLayerNdBridge
