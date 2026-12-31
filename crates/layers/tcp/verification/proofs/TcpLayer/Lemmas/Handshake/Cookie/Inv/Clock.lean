import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Events
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Slots

/-!
# `ClockInv` after a seated cookie confirmation

One `takeGeneral` seats a cookie connection on the LISTEN row in slot `at_`
and takes its confirming <ACK> (RFC 4987 §3.6): the call log grows by the
rebuilt <SYN>, the rebuilt <SYN,ACK>, the <ACK> and its reaction events, all
at the call's clock; the host clock moves to that clock; the slot holds the
final row `c'`. Every other part `ClockInv` reads is kept, so the frame
(`ClockInv.frame`) carries those fields and only the log, clock and row
fields are proved here: the new events are at the new clock, and `c'`'s
clock, ECN hold and fresh-ISN clauses are given (the processed row's
`ProcRowOk.ecn_hold_clock` and `.fresh_isn`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst TcpLayerTopDataKept
open TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The host form's `latest` over a nonempty run of events all at `t`, after a
log whose `latest` is at most `t`, is `t`. -/
theorem latest_append_at {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize} {t : Nat} :
    ∀ (es L : List (CallsEv Msg)),
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest L ≤ t →
      (∀ e ∈ es, e.time = some t) → es ≠ [] →
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (L ++ es) = t
  | [], _, _, _, hne => absurd rfl hne
  | e :: es, L, hle, hall, _ => by
    have h1 : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (L ++ [e]) = t :=
      latest_snoc_at hle (hall e List.mem_cons_self)
    rw [show L ++ e :: es = (L ++ [e]) ++ es by simp]
    cases es with
    | nil => simpa using h1
    | cons e2 es2 =>
      exact latest_append_at (e2 :: es2) (L ++ [e]) (le_of_eq h1)
        (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) (List.cons_ne_nil _ _)

/-- **`ClockInv` after a seated cookie confirmation.** The host `s` with log
`l` takes, at `now`, the confirmation of a cookie for record `nm` on pair `p`;
the host `s'` it leaves has the clock of the call, the same key, owed ring,
turn, deferred mark, cookies and slot count, every slot but `at_` as it was,
and the final row `c'` in slot `at_`; the log grows by the rebuilt <SYN> `r`,
the rebuilt <SYN,ACK> `sx`, the <ACK> `y` and its reaction events `rest`, all
at the call's clock. -/
theorem seated_clockInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {at_ : Usize} {c' : conn.Conn Bf Rn}
    {nm : Nat} {p : Pair Address} {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore}
    {y : Rx} {ym : RecvMore} {rest : List (CallsEv Msg)}
    (hclk : ClockInv mem laws config key cookieKey deviceMtu s l)
    -- the events
    (hxt : y.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    (apart : NoneOwed l p)
    (later : y.seg.isInitialSyn = true → y.d.action = .process → y.d.activeOpen = true)
    -- the host the take leaves
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_key : s'.key = s.key)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_turn : s'.turn = s.turn)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_ck : s'.cookies = s.cookies)
    (hs'_dev : s'.device_mtu = s.device_mtu)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    -- the final row
    (hnow' : c'.now.val ≤ s'.clock.val)
    (hecn : EcnHoldClock c' s'.clock)
    (hfresh : FreshIsnClock key c' s'.clock) :
    ClockInv mem laws config key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) := by
  set t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now with ht_def
  have ht_val : t = max (callTime now) s.clock.val := by
    rw [ht_def]
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
      hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) =
      max (callTime now) s.clock.val
    rw [hlat]
  have hle_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t :=
    latest_le_clock l now
  have hs'_clk_t : s'.clock.val = t := by rw [hs'_clk, ht_val]
  have hat' := at_open (cookieKey := cookieKey) (deviceMtu := deviceMtu) (receiveBytes := config.receive_bytes) (key := key)
    (p := p) (rm := rm) (sm := sm) (ym := ym) hxt synAt synAckAt hrest
  have hnd' : NonDecreasing (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) :=
    nonDecreasing_append_at hclk.non_decreasing hle_l hat'
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
      (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) = t :=
    latest_append_at _ l hle_l
      (fun e he => by rw [← hxt]; exact time_open synAt synAckAt hrest e he)
      (by simp [openEvs])
  have hquiet := quiet_open (p := p) (rm := rm) (sm := sm) (ym := ym) synAt synAckAt hrest
  have hback := slot_back hs'_cnt hs'_other hs'_at
  refine hclk.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
  · clock_same
    case clockLe => rw [hs'_clk]; omega
    case resets =>
      intro before
      have opened := before.opened (nm := nm) (x := ⟨some p, none, .rebuilt (.received r rm)⟩) rfl apart
      simpa only [openEvs, rebuiltRxEv, procEv, List.append_assoc, List.cons_append, List.nil_append] using opened.append
        (.cons (e := rebuiltTxEv nm p sx sm) (.of_none rfl)
          (.append (.of_received later) (internalConnEvs_owe_nothing hrest)))
  · clock_rest
    case clock_lt_far => rw [hs'_clk_t, ht_val]; exact hclk.call_max_lt_far now
    case non_decreasing => exact hnd'
    case clock_eq => rw [hs'_clk_t, hlat']
    case host_time_le =>
      intro e0 he0 ta hta
      rw [toHostLog_append, List.mem_append] at he0
      rcases he0 with he0 | he0
      · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
      · rw [time_of_quiet hquiet e0 he0 ta hta, hxt, hs'_clk_t]
    case row_now_le =>
      intro i r0 hs0
      rcases hback i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        exact hnow'
      · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
    case row_ecn_hold_clock =>
      intro i r0 hs0
      rcases hback i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        exact hecn
      · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
    case row_fresh_isn =>
      intro i r0 hs0
      rcases hback i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        exact hfresh
      · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega)

end TcpLayerCookieInv
