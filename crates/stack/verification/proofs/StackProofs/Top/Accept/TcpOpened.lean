import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpTableRanOpenEntries

/-! # What the user's calls of an OPEN are

`StandsWith.opens_once`: the host calls of an open that was answered with a name opened that connection alone, and it runs
with the options of the socket. `StandsWith.opens_listening`: the same for `listen`, with the endpoint asked for.
`mid` is the table the row was opened in, and `base` the ledger of it: what stood before the call, or that with the row
`accept` added. The calls `early` came before; they left the host `host`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g base : Program} {r : Records} {mid : p.Sockets} {next : p.TcpTable} {handle : sockets.TcpHandle} {slot : Usize}
  {early calls pre post : List (TcpSettleCall × TcpSettleAnswer)} {opens opens' : Usize → Prop} {aborts : Prop}

/-- Host calls that opened nothing are, for the user, OPENs refused and an ABORT of the connection the handle had. -/
theorem around_of_unopened {old new : Option TcpName}
    (unopened : ∀ c ∈ calls, TcpUnopened (opensCall · = true) slot aborts c)
    (aborted : ∀ number, (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (.Taken, [])) ∈ calls →
      old = some ⟨slot, number⟩) : ∀ c ∈ userCalls (tcpHostEvents calls), AroundOpen old new c := by
  induction calls with
  | nil => exact List.forall_mem_nil _
  | cons first rest ih =>
    have rest_ := ih (fun c mem => unopened c (.tail _ mem)) fun number mem => aborted number (.tail _ mem)
    cases unopened first (.head _) with
    | pull => exact rest_
    | refused => exact List.forall_mem_cons.mpr ⟨trivial, rest_⟩
    | abort _ number said =>
      rcases said with rfl | ⟨_, rfl⟩
      · exact List.forall_mem_cons.mpr ⟨aborted number (.head _), rest_⟩
      · exact List.forall_mem_cons.mpr ⟨trivial, rest_⟩

theorem StandsWith.opens_once {nm : TcpName} {asked : TcpHostCall} {es : Slice sockets.TcpEntry} {last : p.TcpTable} {host}
    (stands : StandsWith o s n before m g r)
    (made : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp (early ++ calls) last)
    (table : TcpTableOf o s mid base r) (live : TcpTableLive p m { mid.tcp with host })
    (numbered : TcpNamedNumbered p.tcp { mid.tcp with host })
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens' { mid.tcp with host } calls next)
    (minted : handle.tag ≠ 0#u64) (row : sockets.tcp.TcpSockets.row_of p.tcp { mid.tcp with host } handle = ok (.Ok slot))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref mid.tcp.entries = ok es)
    (split : calls = pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post)
    (opening : opensCall asked = true) (unopened : ∀ c ∈ pre, TcpUnopened (opensCall · = true) slot aborts c)
    (gave : ∀ e, es[slot]? = some e →
      ∃ ts, tcpGiveChangedCalls p.tcp ts nm sockets.tcp.Settings.OPENED e.settings = ok post) :
    handle ∈ base.tcps ∧ OpensOnce (userCalls (tcpHostEvents calls)) (base.nm handle) asked nm ∧
      RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (base.options handle) := by
  have unset := stands.opened_unset (pre := early ++ pre) made
    (show early ++ calls = early ++ pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post by
      rw [split]; simp only [List.append_assoc]) opening
  obtain ⟨_, e, read', here, _, at_, tag⟩ := tcpNamed_of_row (set := { mid with tcp := { mid.tcp with host } }) minted row
  have named : TcpNamed mid handle e := ⟨minted, at_, tag⟩
  cases Library.ok_inj (read'.symm.trans read)
  obtain ⟨_, gave⟩ := gave e here
  subst split
  have opened : userCalls (tcpHostEvents [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))]) = [.opened asked nm] := by
    cases asked <;> first | rfl | cases opening
  refine ⟨(table.tcps handle).mpr ⟨e, named⟩, ?_, ?_⟩
  · refine ⟨userCalls (tcpHostEvents pre), userCalls (tcpHostEvents post), ?_, List.forall_mem_append.mpr
      ⟨around_of_unopened unopened fun number taken => ?_, fun c mem => ?_⟩⟩
    · rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, opened, List.append_assoc]
      rfl
    · rw [List.append_assoc] at ran
      exact table.abort_taken live numbered minted row rfl ran (fun c mem => (unopened c mem).numbers) taken
    · obtain ⟨_, rfl | rfl⟩ := tcpGiveChangedCalls_userCalls gave c mem
      · rfl
      · trivial
  · rw [userCalls_append_tcpHostEvents, userCalls_tcpHostEvents_append, ← List.append_assoc]
    refine runsWith_of_opened gave (table.tcp handle e named).options fun c mem => ?_
    refine (List.mem_append.mp mem).elim (unset c) (noSetOn_hostCalls (fun c mem _ _ _ is => ?_) c)
    rcases List.mem_append.mp mem with early | late
    · exact ((unopened c early).not_set _ _ _ is).elim
    · cases List.mem_singleton.mp late
      cases is
      cases opening

theorem StandsWith.opens_listening {endpoint : sockets.ListenEndpoint} {last : p.TcpTable} {host}
    (stands : StandsWith o s n before m g r)
    (made : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp (early ++ calls) last)
    (table : TcpTableOf o s mid base r) (live : TcpTableLive p m { mid.tcp with host })
    (numbered : TcpNamedNumbered p.tcp { mid.tcp with host })
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp { mid.tcp with host } handle endpoint = ok (.Ok (), next))
    (named : tcpListenCalls p.tcp { mid.tcp with host } handle endpoint = ok calls) :
    handle ∈ base.tcps ∧ ∃ call nm, OpensOnce (userCalls (tcpHostEvents calls)) (base.nm handle) call nm ∧
      ListensAt endpoint call ∧ RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (base.options handle) := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries mid.tcp.entries
  obtain ⟨-, -, -, -, slot, nm, bound, _, pre, post, row, -, port, bound_, -, -, -, -, split, first, -, gave⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, again, listened⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨held, once, runs⟩ := stands.opens_once made table live numbered listened minted row read split rfl
    (fun c mem => tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨e, is⟩ => ⟨_, e, rfl, is⟩))) gave
  refine ⟨held, _, nm, once, ⟨port, slot, bound, rfl, ?_⟩, runs⟩
  unfold sockets.tcp.bound_of at bound_
  repeat' split at bound_
  all_goals simp_all [lift]

#print axioms StandsWith.opens_once
#print axioms StandsWith.opens_listening

end StackAccept
