import Saddle
import Lean

/-! Supplemental dependency check. Walk proof bodies, following only local
module references. Check actual dependencies on the symmetry construction,
continuous programs, measured decision rules and geometric lemmas.
Check.lean separately tests theorem signatures and proof obligations. -/

open Lean in
run_cmd do
  let env ← getEnv
  let symmetry := [`Saddle.Hard.Rotation.preserve_forward,
    `Saddle.Hard.Rotation.preserve_backward,
    `Saddle.Hard.Rotation.swap_invariant,
    `Saddle.Hard.Rotation.State.new_copies,
    `Saddle.Hard.Rotation.State.probe,
    `Saddle.Hard.Rotation.read_state]
  let concrete := [`Saddle.Hard.Rotation.saddleR, `Saddle.Hard.Rotation.stepR,
    `Saddle.Hard.Rotation.concrete_frames, `Saddle.Hard.Rotation.fixed_info]
  let endpoints := [`Saddle.Hard.Sample.full_random_bound,
    `Saddle.Hard.Sample.G_random_bound, `Saddle.Hard.Sample.gradient_all,
    `Saddle.Hard.Sample.gradient_G, `Saddle.Hard.Sample.sharp_full,
    `Saddle.Hard.Sample.sharp_G, `Saddle.Hard.Rotation.tridiagonal_tail]
  let upper := [`Saddle.Oracle.Trace.solve_all, `Saddle.Oracle.Trace.Linked.outer_step,
    `Saddle.Oracle.Trace.Linked.level, `Saddle.Oracle.Trace.Linked.small,
    `Saddle.Oracle.Trace.Reads.two, `Saddle.Oracle.Trace.Halves.accuracy,
    `Saddle.Oracle.Trace.Reads.halve, `Saddle.Oracle.Trace.certify,
    `Saddle.Oracle.Trace.relative_budget, `Saddle.Energy.Run.contraction,
    `Saddle.Energy.base_contraction]
  let tape := [`Saddle.Hard.Sample.Tape.whole, `Saddle.Hard.Sample.Tape.first,
    `Saddle.Hard.Sample.Tape.output, `Saddle.Hard.Sample.joint_iff_finite,
    `Saddle.Hard.Sample.criterion_iff, `Saddle.Hard.Sample.JointRules.index]
  let general := [`Saddle.Oracle.Trace.Finite.measurable_policy,
    `Saddle.Oracle.Trace.Finite.stopped, `Saddle.Oracle.Trace.Finite.each_read,
    `Saddle.Oracle.Trace.Finite.end_read]
  let free := [`Saddle.Hard.Sample.Multi.single_joint, `Saddle.Hard.Sample.Multi.seek_meas,
    `Saddle.Hard.Sample.Multi.simulation, `Saddle.Hard.Sample.Multi.actual,
    `Saddle.Hard.Sample.Multi.cost, `Saddle.Hard.Sample.criterion_iff]
  let axis := [`Saddle.Hard.Sample.random_first, `Saddle.Hard.Sample.axis_charge,
    `Saddle.Hard.Sample.Multi.fixed_G, `Saddle.Hard.Sample.smooth_section]
  let pureAxis := axis ++ [`Saddle.Hard.Sample.Multi.pure_axis,
    `Saddle.Hard.Sample.Multi.Pure.simulation, `Saddle.Hard.Sample.Multi.Pure.seek_free]
  let randomAxis := axis ++ free ++ [`Saddle.Hard.Sample.Multi.price_axis,
    `Saddle.Hard.Sample.Multi.reduction, `Saddle.Hard.Sample.Multi.actual_price]
  let base := endpoints.map fun root ↦
    (root, if root == `Saddle.Hard.Rotation.tridiagonal_tail then symmetry else symmetry ++ concrete)
  let extra : List (Name × List Name) := [
    (`Saddle.Hard.paper_hidden, [`Saddle.Curvature.Phi_bound, `Saddle.Chain.coupling_skew,
      `Saddle.Chain.coupling_dx, `Saddle.Chain.coupling_dy, `Saddle.Chain.coupling_smooth,
      `Saddle.Chain.coupling_near_diagonal, `Saddle.Chain.coupling_near_origin]),
    (`Saddle.Hard.LocalBlock.paper_local, [`Saddle.Hard.block_bound,
      `Saddle.Hard.mixed_local, `Saddle.Hard.B1_hidden, `Saddle.Hard.LocalBlock.slopes,
      `Saddle.Hard.LocalBlock.origin, `Saddle.Hard.LocalBlock.support,
      `Saddle.Hard.LocalBlock.field_smooth, `Saddle.Hard.left_range, `Saddle.Hard.slope_bound]),
    (`Saddle.Hard.paper_chain, [`Saddle.Hard.Design.good, `Saddle.Hard.Design.support,
      `Saddle.Hard.Design.exact_grad, `Saddle.Hard.Sample.center_saddle, `Saddle.Oracle.Full.saddle_exists]),
    (`Saddle.Hard.Sample.Multi.Partial.simulations,
      [`Saddle.Hard.Sample.Multi.Partial.one_for_one, `Saddle.Hard.Sample.Multi.Partial.two_for_one,
       `Saddle.Hard.Sample.Multi.Partial.joint_finite, `Saddle.Hard.Sample.Multi.Partial.paired]),
    (`Saddle.Hard.Sample.paper_partial, symmetry ++ concrete ++
      [`Saddle.Hard.Sample.paper_G, `Saddle.Hard.Sample.Multi.Partial.partial_price,
       `Saddle.Hard.Sample.Multi.Partial.simulations]),
    (`Saddle.Hard.Sample.paper_full, upper ++ tape ++ symmetry ++ concrete),
    (`Saddle.Hard.Sample.paper_G, upper ++ tape ++ symmetry ++ concrete ++
      [`Saddle.Hard.Sample.Tape.regular_paid,`Saddle.Hard.Sample.Tape.paid_exact]),
    (`Saddle.Hard.Sample.Multi.first_separate, upper ++ [`Saddle.Hard.Sample.Multi.first_run,
      `Saddle.Hard.Sample.Multi.execute, `Saddle.Hard.Sample.Multi.compile,
      `Saddle.Hard.Sample.Tape.schedule, `Saddle.Hard.Sample.Tape.whole]),
    (`Saddle.Hard.Sample.Multi.price_G, free ++ symmetry ++ concrete),
    (`Saddle.Hard.Sample.Multi.price_f, free),
    (`Saddle.Hard.Sample.Multi.price_g, free),
    (`Saddle.Hard.Sample.Multi.price_f_rate, randomAxis ++
      [`Saddle.Hard.Sample.smooth_f, `Saddle.Hard.Sample.Multi.fixed_g]),
    (`Saddle.Hard.Sample.Multi.price_g_rate, randomAxis ++
      [`Saddle.Hard.Sample.smooth_g, `Saddle.Hard.Sample.Multi.fixed_f]),
    (`Saddle.Hard.Sample.Multi.pure_f_rate, pureAxis ++
      [`Saddle.Hard.Sample.smooth_f, `Saddle.Hard.Sample.Multi.fixed_g]),
    (`Saddle.Hard.Sample.Multi.pure_g_rate, pureAxis ++
      [`Saddle.Hard.Sample.smooth_g, `Saddle.Hard.Sample.Multi.fixed_f]),
    (`Saddle.Oracle.Trace.Finite.no_root, free ++ symmetry ++ concrete),
    (`Saddle.Oracle.Trace.Finite.full, upper ++ general),
    (`Saddle.Oracle.Trace.Finite.separate, upper ++ general),
    (`Saddle.Oracle.Trace.Finite.coupling, upper ++ general ++
      [`Saddle.Oracle.Trace.Finite.regular_paid, `Saddle.Oracle.Trace.Finite.paid_exact]),
    (`Saddle.Oracle.Trace.Finite.common, upper ++ general),
    (`Saddle.Oracle.Trace.Finite.common_price, symmetry ++ concrete),
    (`Saddle.Oracle.Trace.Finite.one_call, general),
    (`Saddle.Hard.Sample.paper_cut, [`Saddle.Hard.Sample.arbitrary_embedding,
      `Saddle.Hard.Sample.align, `Saddle.Hard.Sample.extendBlock,
      `Saddle.Hard.Sample.local_tail, `Saddle.Hard.Sample.radii, `Saddle.Hard.Sample.local_certificate,
      `Saddle.Hard.Sample.subFull, `Saddle.Hard.Sample.lift_control]),
    (`Saddle.PaperCheck.sharp, upper ++ symmetry ++ [
      `Saddle.Hard.Sample.sharp_measurable_full, `Saddle.PaperCheck.upper_budget,
      `Saddle.PaperCheck.same_book, `Saddle.PaperCheck.first_run,
      `Saddle.PaperCheck.measurable_implementation, `Saddle.PaperCheck.paid]),
    (`Saddle.PaperCheck.sharp_max, upper ++ symmetry ++ [
      `Saddle.PaperCheck.sharp, `Saddle.PaperCheck.max_compare,
      `Saddle.Hard.Sample.sharp_measurable_full, `Saddle.PaperCheck.upper_budget,
      `Saddle.PaperCheck.paid]),
    (`Saddle.PaperCheck.wang_li_lower, symmetry ++ [
      `Saddle.PaperCheck.sphere_price, `Saddle.PaperCheck.max_compare,
      `Saddle.Hard.Sample.wl_rate, `Saddle.Hard.Sample.wl_unit,
      `Saddle.Hard.Sample.wl_diag, `Saddle.Hard.Sample.wl_cross, `Saddle.Hard.Sample.wl_mixed,
      `Saddle.Hard.Sample.finite_family, `Saddle.Hard.Rotation.paper_band,
      `Saddle.Hard.Sample.Dilation.resize, `Saddle.Hard.Sample.Dilation.books,
      `Saddle.Hard.Sample.Dilation.predicted, `Saddle.Hard.Sample.Dilation.legal,
      `Saddle.Hard.Sample.RadiusLaw.expected, `Saddle.Hard.Sample.joint_iff_finite]),
    (`Saddle.PaperCheck.intro_no_root, free ++ symmetry ++ [
      `Saddle.PaperCheck.intro_price, `Saddle.Comparison.equivalent,
      `Saddle.Comparison.unbounded_gap, `Saddle.Hard.Sample.Multi.price_G]),
    (`Saddle.PaperCheck.ratio_peak, [`Saddle.PaperCheck.ratio_eq]),
    (`Saddle.Hard.Rotation.paper_band, symmetry ++ [`Saddle.Hard.Rotation.band_saddle,
      `Saddle.Hard.Rotation.pole_length, `Saddle.Hard.Rotation.tridiagonal_tail]),
    (`Saddle.Hard.Rotation.layered_tail, symmetry ++ [`Saddle.Hard.Rotation.layered_tail_at,
      `Saddle.Hard.Rotation.tridiagonal_tail, `Saddle.Hard.Sample.Frame.Copies.small,
      `Saddle.Hard.Rotation.Layered.controls, `Saddle.Hard.Rotation.Layered.center,
      `Saddle.Hard.Rotation.Layered.cross, `Saddle.Hard.Rotation.band_saddle,
      `Saddle.Hard.Rotation.pole_length, `Saddle.Hard.Rotation.stop_output,
      `Saddle.Hard.Rotation.predict_meas])]
  for (root,expected) in base ++ extra do
    let mut seen := NameSet.empty
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some i := env.getModuleIdxFor? name | continue
      unless (`Saddle).isPrefixOf env.header.moduleNames[i.toNat]! do continue
      let some info := env.find? name | throwError "Unknown declaration {name}"
      let some proof := info.value? (allowOpaque := true) | continue
      for used in proof.getUsedConstants do
        unless seen.contains used do todo := used :: todo
    for target in expected do
      unless seen.contains target do throwError "{target} was not reached from {root}"
    logInfo m!"PASS {root}\n  {expected}"
