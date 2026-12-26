import LinkLayer.Top.SolicitsPlain
import StackProofs.Top.Accept.LinkGivenRecord
import StackProofs.Top.Accept.LostStand
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # An IPv6 hop that Link refused had its lookup fail

Link, with IPv6 on and an address of its own, refuses a hop for a local network error only while it holds the hop back
after a failed lookup (`refused_cools6`). Link asked for such a hop, and told IP that it is unreachable or still owes IP
that (`refused_lost6`). -/

open Aeneas Aeneas.Std
open _root_.Link.Calls (Config SendRefusable State)
open _root_.Link.Nd (Ip6 loopback unspecified)
open LinkLayerForm StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {c : Config} {a : Ip6} {bytes : Nat}

/-- **Link, with an address, refuses an IPv6 hop** for a local network error only while it holds the hop back. -/
theorem refused_cools6 {q : State} (refused : SendRefusable c q a.toList bytes .localNetwork)
    (on : q.nd.ipv6Disabled = false) (some_ : q.nd.own ≠ []) (named : a ≠ unspecified) (away : a ≠ loopback) :
    ∃ til, q.nd.failedUntil a = some til := by
  rcases refused with ⟨no, -⟩ | ⟨-, four, -⟩ | ⟨-, -, off⟩ | ⟨-, b, same, -, is | is | ⟨-, ⟨none_, test⟩ | ⟨-, til, cools, -⟩⟩⟩
  · cases no
  · simp at four
  · simp [on] at off
  all_goals obtain rfl := Vector.toList_inj.mp same
  · exact absurd is named
  · exact absurd is away
  · obtain ⟨o, own⟩ := List.exists_mem_of_ne_nil _ some_
    cases status : o.status with
    | tentative d => exact absurd ⟨o, own, d, status⟩ test
    | assigned => exact absurd ⟨o.address, List.any_eq_true.mpr ⟨o, own, by simp [status]⟩⟩ none_
  · exact ⟨til, cools⟩

/-- No solicitation on the record of a reached state has an extension header. -/
theorem plain_solicits {p : PublicProfile} {n : Nat} {state : p.State} {m : PublicModel p} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) : PlainSolicits r.linkLog := by
  intro t target act opts ip icmp reply wire here
  rw [records.linkLog] at here
  obtain ⟨e, there, is⟩ := List.mem_map.mp here
  obtain rfl : e = .normal (.ns t target act opts ip icmp reply wire) := by
    cases e with
    | normal ev => cases ev <;> cases is; rfl
    | _ => cases is
  have logged := List.mem_of_mem_drop there
  obtain ⟨_, -, held⟩ := reached.link_log_held
  cases medium : m.base.medium with
  | Ip =>
    obtain ⟨_, runs, -⟩ := link_own6_from_rows held
    obtain ⟨_, _, _, -, ⟨-, ether, -⟩, -⟩ := LinkMtu.runs_mem runs logged
    exact Bool.noConfusion (ether.symm.trans (reached.bareIp.trans (by rw [medium])))
  | Ethernet =>
    by_cases six : 1280 ≤ m.base.mtu.val <;> simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at held <;>
      exact held.1.solicits_plain logged

variable {s : Settings} {log : List LinkConfigEv} {more : List LinkEvent} {q : LinkConfigState}

/-- A lookup that failed in one run of Link's record failed in each, and stays failed. -/
theorem LookupFailed.lost {hop : List UInt8}
    (runs : Machines.Rfc.Runs (· = linkConfigInit s.link) (LinkConfigStep s.link) log q)
    (failed : LookupFailed s.link (log.map .of) (.of q) hop) : LookupLost s (log.map .of ++ more) hop := by
  refine LookupLost.more (fun x record => ?_) _
  obtain ⟨_, rfl, again⟩ := runs_back runs record
  exact { failed with told := failed.told.imp_left (linkConfigRuns_agree runs again).2.owedUp_perm.mem_iff.mp }

/-- **An IPv6 hop that Link refused had its lookup fail**, when Link has IPv6 on and an address. -/
theorem refused_lost6 (runs : Machines.Rfc.Runs (· = linkConfigInit s.link) (LinkConfigStep s.link) log q)
    (setters : BySetters log) (never : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log.map .of ++ more)
    (plain : PlainSolicits (log.map .of ++ more)) (refused : SendRefusable c q.state a.toList bytes .localNetwork)
    (on : q.state.nd.ipv6Disabled = false) (some_ : q.state.nd.own ≠ []) (named : a ≠ unspecified) (away : a ≠ loopback) :
    LookupLost s (log.map .of ++ more) a.toList :=
  let ⟨_, cools⟩ := refused_cools6 refused on some_ named away
  (cooled_hop6 (runs_of setters runs) (fun why dropped here => never why dropped (List.mem_append_left _ here))
    (fun _ _ _ _ _ _ _ _ here => plain _ _ _ _ _ _ _ _ (List.mem_append_left _ here)) cools).lost runs

end StackAccept
