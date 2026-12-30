import StackProofs.Top.Accept.CrossedTcp
import StackProofs.Top.Accept.UdpItemsCrossed

/-! # The whole-stack statement, `Crossed.answered` and `Crossed.segments`

A reached state has the answers of the units on every side (`PublicCrossed.upper`), and TCP's relation says which
segments its log has as refused (`TcpLeftRel`). UDP's log keeps two kinds of items apart. A refusal of the one kind
came right behind its own request, so each kind by itself is `Answered` too. -/

open fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem Answered.split {Bl Ab Rq Ur Rd Rf Q A N : Type} {a later : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {e : Ev Bl Ab Rq Ur Rd Rf Q A N} (each : Answered (a ++ e :: later)) (taken : ∀ why, e ≠ .unsent why) :
    Answered a ∧ Answered (e :: later) := by
  fun_induction Answered a with
  | case1 _ _ _ ih => exact ih each
  | case2 asked rest none_ =>
    cases rest with
    | nil => cases e <;> first | exact (taken _ rfl).elim | exact each.elim
    | cons next _ => cases next <;> first | exact (none_ _ _ rfl).elim | exact each.elim
  | case3 => exact each.elim
  | case4 next rest _ _ _ ih =>
    refine ih ?_
    rw [List.cons_append] at each
    unfold Answered at each
    split at each <;> grind
  | case5 => exact ⟨trivial, each⟩

private theorem ordinary_answered {log : PublicUdpLog} {items : List UdpItem} (reads : UdpItemsOf log items) :
    ∀ later, Answered (passedIn items ++ later) → Answered (ordinaryIn items ++ later) := by
  induction reads with
  | model item _ ih =>
    exact fun later each => by simpa [ordinaryIn] using ih (item :: later) (by simpa [passedIn] using each)
  | wrote _ _ _ _ ih | later _ ih | waits _ ih | passedUp _ _ ih | refused _ _ _ _ ih =>
    intro later each
    simp only [passedIn, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_assoc,
      List.cons_append, List.nil_append] at each
    have both := (ih _ each).split nofun
    simpa [ordinaryIn] using both.1.append (by simpa [Answered] using both.2)
  | _ => simp_all [passedIn, ordinaryIn]

private theorem apart_answered {log : PublicUdpLog} {items : List UdpItem} (reads : UdpItemsOf log items) :
    Answered (apartIn items) := by
  induction reads with
  | nil => trivial
  | wrote _ _ _ _ ih | later _ ih | waits _ ih | passedUp _ _ ih | refused _ _ _ _ ih =>
    simpa [apartIn] using ih.append (by simp [Answered])
  | _ => simpa [apartIn]

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}

theorem crossed_answered (reached : PublicReached p state m) (records : RecordsOf n m r) :
    Answered r.tcpEvents ∧ Answered (passedIn r.udpLog) ∧ Answered (ordinaryIn r.udpLog) ∧
      Answered (apartIn r.udpLog) := by
  obtain ⟨_, _, crossing, _, _, _, answered⟩ := reached.crossed.upper
  obtain rfl := records.udpLog.crossed_eq crossing
  exact ⟨records.tcpEvents ▸ answered.first, answered.second,
    by simpa using ordinary_answered records.udpLog [] (by simpa using answered.second), apart_answered records.udpLog⟩

theorem crossed_segments (reached : PublicReached p state m) (records : RecordsOf n m r) {o : Offsets} {s : Settings}
    (rules : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle s.tcp s.mtu s.tcpKey s.cookieKey)
    (config : s.tcp = m.base.tcpCfg) (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey)
    (cookieKey : s.cookieKey = m.base.cookieKey) :
    (downs r.tcpEvents).map isRequest = r.tcpLog.flatMap fun e =>
      ((tcpRules o s).down e).map fun _ => ((tcpRules o s).below e).any isRefusal := by
  rw [rules, config, mtu, key, cookieKey, records.tcpLog, records.tcpEvents]
  exact reached.tcp.2.2.1

#print axioms crossed_answered
#print axioms crossed_segments

end StackAccept
