import RfcFormTcpHost

/-! # No rebuilt entry without a cookie tag

`Inc.Ok` reads a connection log's endpoint rules with the cookie flag
`c.own.any Ev.isRebuilt` (RFC 4987 3.6: a connection opened from a SYN cookie
rebuilds its <SYN> and <SYN,ACK>). The host rules allow a rebuilt entry only
with a cookie tag (`cookieOpensOk_none_iff`), so under `HostReads` with no tag
every record's own events have none and the flag is `false`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookie

variable {Message : Type}

theorem conn_mem_of_mem_subLog {nm : Nat} {x : Tagged Message}
    {log : List (HostEv Message)} (h : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => cases h
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at h
      split at h
      · rename_i same
        subst same
        rcases List.mem_cons.mp h with rfl | later
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih later)
      · exact List.mem_cons_of_mem _ (ih h)
    | _ => exact List.mem_cons_of_mem _ (ih (by simpa only [subLog] using h))

/-- Under `HostReads` with no cookie tag, no record's own events hold a
rebuilt entry: the cookie flag of `Inc.Ok` is `false`. -/
theorem own_rebuilt_false {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs) {nm : Nat} (named : nm ∈ names log)
    {c : Inc Message} (mem : c ∈ cs nm) : c.own.any Ev.isRebuilt = false := by
  have noneRebuilt := (cookieOpensOk_none_iff log cs).mp reads.2.cookieOpensOk
  rw [List.any_eq_false]
  intro e inOwn isRebuilt
  have flat : e ∈ ((cs nm).map fun d => d.own).flatten :=
    List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, mem, rfl⟩, inOwn⟩
  rw [← (reads.1 nm named).ownEvents] at flat
  obtain ⟨x, inSub, rfl⟩ := List.mem_map.mp flat
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog inSub)
  cases hx : x.ev with
  | rebuilt en => exact noneRebuilt i nm x en at_i hx
  | _ => rw [hx] at isRebuilt; cases isRebuilt

/-- Under `HostReads` with no cookie tag, no event of a record is rebuilt. -/
theorem not_rebuilt_of_reads {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs) {nm : Nat} {x : Tagged Message}
    (member : x ∈ subLog nm log) (en : Entry Message) : x.ev ≠ .rebuilt en := by
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog member)
  exact (cookieOpensOk_none_iff log cs).mp reads.2.cookieOpensOk i nm x en at_i

end TcpLayerCookie
