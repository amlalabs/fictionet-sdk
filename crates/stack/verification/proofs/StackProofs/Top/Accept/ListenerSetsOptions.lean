import StackProofs.Top.Accept.ListenerLater
import StackProofs.Top.Accept.ListenerList
import StackProofs.Top.Accept.ListenerOnward
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Accept.ReadsListener

/-! # The law of `set_listener_options`

`ListenerAlong.sets_options`: each socket of the list is asked in turn. The list may hold one socket twice: it gets the same options
once more, so what the call told of it the first time stands (`TellsTcp.later_options`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss : p.Sockets} {table last : p.TcpTable}
  {began g : Program} {r more : Records} {step : Step} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What the call told from one point on, and what it left of each connection: it runs with the options, or no SET was on it. -/
structure OptionsSet (s : Settings) (n : Nat) (i : p.Iface) (began : Program) (r : Records) (step : Step)
    (options : sockets.tcp.TcpOptions) (ss : p.Sockets) (last : p.TcpTable) (g : Program) (more : Records)
    (here : Option sockets.TcpHandle) (left : Usize) (answer : core.result.Result Unit sockets.tcp.OptionsError)
    (told : Program) (later : Records) : Prop where
  stands : ListenerAlong s n i began r step { ss with tcp := last } told (more.and later)
  onward : ListenerOnward s (r.and more) (fun _ => True) (fun _ => False) ss { ss with tcp := last } g told later
  parts : ListenerParts s r (fun call => ∃ h answer, call = .tcpOptions h options answer) g more told (more.and later)
  rows : ∀ slot, TcpRowSendKept TcpMem slot ss.tcp.host last.host
  runs : ∀ h ∈ g.tcps, ∀ nm, g.nm h = some nm → NoSetOn nm (userCalls later.tcpEvents) ∨
    RunsWith (userCalls (r.and (more.and later)).tcpEvents) nm options
  sets : SetsAll codeOffsets s (r.and (more.and later)) step options (userCalls later.tcpEvents) g
    (g.socketsFrom here left.val) told answer

/-- One socket is asked. -/
private theorem ListenerAlong.asks (along : ListenerAlong s n i began r step ss g more) (one : AtInterface i step)
    (minted : h.tag ≠ 0#u64) {answer} (set : sockets.tcp.TcpSockets.set_options p.tcp ss.tcp h options = ok (answer, table)) :
    ∃ told later, ListenerAlong s n i began r step { ss with tcp := table } told (more.and later) ∧
      ListenerOnward s (r.and more) (· = h) (fun _ => False) ss { ss with tcp := table } g told later ∧
      ListenerParts s r (fun call => ∃ h answer, call = .tcpOptions h options answer) g more told (more.and later) ∧
      TellsTcp codeOffsets s (r.and (more.and later)) step (userCalls later.tcpEvents) g told (.tcpOptions h options answer) := by
  obtain ⟨dev, _, -⟩ := along.stands
  let call : PublicCall (p.on p.driver) ⟨i, dev, ss⟩ ⟨i, dev, { ss with tcp := table }⟩ :=
    .setTcpOptions h minted options answer table (StackEffect.tcp_view_set_options p.tcp ▸ set)
  obtain ⟨part, later, told, shown, tells, after⟩ := along.call call rfl one
  have said : part.call = .tcpOptions h options answer := shown.said
  have onward := along.onward call rfl shown tells
  have told_ := tells.tells
  rw [said] at told_ onward
  exact ⟨told, later, after, onward.mono (by simp [socketOf, eq_comm]) (by simp), .one tells ⟨h, answer, said⟩,
    by cases answer <;> exact told_⟩

/-- **The law of `set_listener_options`**, from the socket `here` on. -/
theorem ListenerAlong.sets_options {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (along : ListenerAlong s n i began r step ss g more) (one : AtInterface i step)
    (run : SetEachRun p.tcp options ss.tcp here left answer last) (minted : ∀ h, here = some h → h.tag ≠ 0#u64) :
    ∃ told later, OptionsSet s n i began r step options ss last g more here left answer told later := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  have done_ {ss : p.Sockets} {g more here} {left : Usize} {answer} (along : ListenerAlong s n i began r step ss g more)
      (over : left = 0#usize ∨ here = none)
      (is : (if options.hop_limit = some 0#u8 then .Err .InvalidOption else .Ok ()) = answer) :
      ∃ told later, OptionsSet s n i began r step options ss ss.tcp g more here left answer told later := by
    refine ⟨g, {}, by rwa [Records.and_nothing], .refl, by rw [Records.and_nothing]; exact .start, fun _ => .refl _ _,
      fun _ _ _ _ => .inl nofun, ?_⟩
    rw [show g.socketsFrom here left.val = [] by rcases over with rfl | rfl <;> [rfl; cases left.val <;> rfl], ← is]
    exact .all
  generalize is : ss.tcp = table at run
  induction run generalizing ss g more with
  | invalid over hop => subst is; exact done_ along over (ite_eq_left hop)
  | end_ over hop => subst is; exact done_ along over (ite_eq_right hop)
  | @refused _ table' h left why some_ set =>
    subst is
    obtain ⟨told, later, after, onward, parts, quiet, rfl, no⟩ := along.asks one (minted h rfl) set
    refine ⟨told, later, after, onward.mono (by simp) (by simp), parts, fun slot =>
      (tcpSockets_set_options_frame laws entries slot set).row, fun _ _ _ _ =>
        .inl fun _ here => absurd (quiet ▸ here) List.not_mem_nil, ?_⟩
    rw [quiet, (Nat.succ_pred_eq_of_pos some_).symm]
    exact .refused ⟨rfl, rfl, no⟩
  | @set _ table' last next h left less answer count set follows _ ih =>
    subst is
    obtain ⟨mid, first, after, onward, parts, told_⟩ := along.asks one (minted h rfl) set
    obtain ⟨_, _, stood⟩ := after.stands
    obtain ⟨told, later, done⟩ := ih after (fun k is => stood.with_.table.tagged.next_of (is ▸ follows)) rfl
    have ⟨has, mid_, _, _, runs⟩ := told_
    obtain ⟨tcps, nm, follows_⟩ : mid.tcps = g.tcps ∧ mid.nm = g.nm ∧ mid.follows = g.follows := by
      rw [mid_]; exact ⟨rfl, rfl, rfl⟩
    have events : userCalls (first.and later).tcpEvents = userCalls first.tcpEvents ++ userCalls later.tcpEvents := by
      obtain ⟨_, is⟩ := done.onward.events
      rw [show (first.and later).tcpEvents = first.tcpEvents ++ later.tcpEvents from rfl, is, userCalls_append_tcpHostEvents]
    obtain ⟨_, later_⟩ := done.onward.events
    have is_ : next = g.follows h := by
      obtain ⟨found, row⟩ := tcp_row_of_returns table' h
      cases found with
      | Ok _ =>
        have next_ := stood.with_.program.next_of (minted h rfl) row
        exact (Library.ok_inj (follows.symm.trans next_)).trans (congrFun follows_ h)
      | Err _ => exact (stood.with_.program.tcp_not_refused (tcps ▸ has : h ∈ mid.tcps) row).elim
    have runs_ : ∀ k ∈ g.tcps, ∀ nm, g.nm k = some nm → NoSetOn nm (userCalls later.tcpEvents) ∨
        RunsWith (userCalls ((r.and (more.and first)).and later).tcpEvents) nm options := by
      rw [Records.and_and, ← tcps, ← nm]; exact done.runs
    obtain ⟨_, _, end_⟩ := done.stands.stands
    refine ⟨told, first.and later, Records.and_and ▸ done.stands,
      (onward.trans (Records.and_and ▸ done.onward)).mono (by simp) (by simp), Records.and_and ▸ parts.trans done.parts,
      fun slot => (tcpSockets_set_options_frame laws entries slot set).row.trans (done.rows slot), fun k held nm named => ?_, ?_⟩
    · rw [← Records.and_and, ← Records.and_and, Records.and_and (more := more)]
      refine (runs_ k held nm named).symm.elim .inr fun unset => ?_
      by_cases is : k = h
      · subst is; exact .inr ((runs nm named).later later_ unset)
      · refine .inl ?_
        rw [events]
        exact fun call here => (List.mem_append.mp here).elim ((onward.others k held is).unset nm named call) (unset call)
    · rw [events, count, Program.socketsFrom, Option.elim_some, ite_eq_left has]
      have last_ := end_.with_
      rw [← Records.and_and (r := r) (more := more.and first)] at last_
      have sets := done.sets
      rw [is_, Program.socketsFrom_congr tcps follows_] at sets
      rw [← Records.and_and, ← Records.and_and, Records.and_and (more := more)]
      refine .one (told_.later_options stood.with_ last_ (congrFun nm h) later_ done.onward.kept
        fun nm named => ⟨done.rows _, runs_ h has nm named⟩) (by rwa [Records.and_and])

end StackAccept
