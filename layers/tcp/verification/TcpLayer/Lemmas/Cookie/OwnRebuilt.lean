import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame

/-! # A record's rebuilt events, at any cookie tag

With a cookie tag a record's own events may hold rebuilt entries: the
<SYN> and <SYN,ACK> of a connection opened from a cookie (RFC 4987 3.6).
`CookieOpensOk` allows nothing else, so a rebuilt event of a record is a
received or a sent segment. With no tag there is none (`own_rebuilt_false`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookie

variable {Message : Type}

/-- A record's rebuilt event is a received or a sent segment, at any tag. -/
theorem own_rebuilt_shape {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log)
    {c : Inc Message} (mem : c ∈ cs nm) {e : Entry Message} (inOwn : Ev.rebuilt e ∈ c.own) :
    (∃ r m, e = .received r m) ∨ ∃ s sm, e = .sent s sm := by
  have flat : Ev.rebuilt e ∈ ((cs nm).map fun d => d.own).flatten :=
    List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, mem, rfl⟩, inOwn⟩
  rw [← (reads.1 nm named).ownEvents] at flat
  obtain ⟨x, inSub, hx⟩ := List.mem_map.mp flat
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog inSub)
  exact rebuilt_received_or_sent reads.2.cookieOpensOk at_i hx

theorem mem_subLog_of_conn_mem' {nm : Nat} {y : Tagged Message} {log : List (HostEv Message)}
    (h : HostEv.conn nm y ∈ log) : y ∈ subLog nm log := by
  induction log with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | later
    · simp [subLog]
    · cases e with
      | conn n z =>
        simp only [subLog]
        split
        · exact List.mem_cons_of_mem _ (ih later)
        · exact ih later
      | _ => simpa only [subLog] using ih later

/-- **No rebuilt event in a quiet extension.** A record's events appended
after `log` that take nothing from IP (`below = []`) hold no rebuilt entry,
at any tag: a rebuilt <SYN> or <SYN,ACK> is followed, in the same record,
by the <ACK> it was rebuilt from (`CookieOpensOk`), which IP gave. -/
theorem no_rebuilt_of_quiet_suffix {tag : Option Cookie.Tag} {log ext : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} (h : CookieOpensOk tag (log ++ ext) cs)
    (quiet : ∀ x ∈ subLog nm ext, x.ev.below = []) :
    ∀ x ∈ subLog nm ext, ∀ en, x.ev ≠ .rebuilt en := by
  -- the <ACK> of an open at index `j` of the whole log, at or past `log`, is in `ext`
  have ackInExt : ∀ j (y : Tagged Message) (r : Rx) (m : RecvMore), log.length ≤ j →
      (log ++ ext)[j]? = some (.conn nm y) → y.ev = .entry (.received r m) → False := by
    intro j y r m le at_j recv
    rw [List.getElem?_append_right le] at at_j
    have mem := mem_subLog_of_conn_mem' (List.mem_of_getElem? at_j)
    have below := quiet y mem
    rw [recv] at below
    simp [Ev.below] at below
  intro x member en rebuilt
  obtain ⟨k, at_k⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog member)
  have at_j : (log ++ ext)[log.length + k]? = some (.conn nm x) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact at_k
  rcases h.2 _ nm x en at_j rebuilt with ⟨r, m, rfl⟩ | ⟨s, sm, rfl, pos, x', r, m, before, isRecv⟩
  · obtain ⟨p, _, _, _, _, y, my, _, _, _, _, -, -, -, -, h2, -⟩ := h.1 _ nm x r m at_j rebuilt
    exact ackInExt _ _ y my (by omega) h2 rfl
  · obtain ⟨p, _, _, _, _, y, my, _, _, _, _, -, -, -, -, h2, -⟩ := h.1 _ nm x' r m before isRecv
    exact ackInExt _ _ y my (by omega) h2 rfl

end TcpLayerCookie
