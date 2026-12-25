/**
 * What a component's code may do. The libraries that it draws with are trusted. The code between them and Lean's description (`Part`) is not taken on trust for these:
 *
 * - It gets at nothing but its props, `say`, and the libraries in TRUSTED: no document, network, storage, timer, or code made of a text.
 * - It changes nothing that isn't its own: no part of a library, no prototype, no element.
 * - It says something only in answer to what somebody did (GESTURES), never because it is drawn.
 *
 * Whether the words of `shows` can be seen and `acts` holds is for a test in a browser (`test/parts.ts`). This is about what no such test can find: what code does only at times.
 * It goes by the types of TypeScript, so the files have to pass its check, and nothing in them may have the type `any`, by which all else could get past.
 */
import ts from 'typescript'

/** The libraries, and what of each may be used. A name that isn't here is refused, so one that leads out of a component has to be let in by somebody. */
export const TRUSTED: Readonly<Record<string, readonly string[]>> = {
  react: ['useCallback', 'useId', 'useMemo', 'useState', 'Fragment'],
  '@internationalized/date': ['CalendarDate', 'parseDate'],
  'react-aria-components': ['Button', 'Calendar', 'CalendarCell', 'CalendarGrid', 'Cell', 'Checkbox', 'CheckboxGroup', 'Collection', 'Column', 'ComboBox', 'DateInput', 'DatePicker', 'DateSegment', 'Dialog', 'Disclosure',
    'DisclosurePanel', 'FieldError', 'GridList', 'GridListItem', 'Group', 'Heading', 'Input', 'Label', 'Link', 'ListBox', 'ListBoxItem', 'ListLayout', 'Menu', 'MenuItem', 'MenuTrigger', 'Meter', 'Modal', 'ModalOverlay',
    'NumberField', 'Popover', 'Radio', 'RadioGroup', 'Row', 'Select', 'SelectValue', 'Slider', 'SliderOutput', 'SliderThumb', 'SliderTrack', 'Switch', 'Tab', 'TabList', 'TabPanel', 'Table', 'TableBody', 'TableHeader',
    'TableLayout', 'Tabs', 'TextArea', 'TextField', 'ToggleButton', 'ToggleButtonGroup', 'Tree', 'TreeItem', 'TreeItemContent', 'useDragAndDrop', 'Virtualizer'],
  '@mui/material': ['Accordion', 'AccordionDetails', 'AccordionSummary', 'Alert', 'AlertTitle', 'Autocomplete', 'Avatar', 'Box', 'Button', 'Checkbox', 'Chip', 'createFilterOptions', 'createTheme', 'Dialog', 'DialogContent',
    'DialogTitle', 'Drawer', 'FormControl', 'FormControlLabel', 'FormGroup', 'FormLabel', 'IconButton', 'InputAdornment', 'LinearProgress', 'Menu', 'MenuItem', 'Radio', 'RadioGroup', 'Rating', 'Slider', 'Stack', 'Switch',
    'Tab', 'Tabs', 'TextField', 'ThemeProvider', 'ToggleButton', 'ToggleButtonGroup', 'Typography'],
}
/** The files of this package that a component may use: its helpers, which are trusted, and other components, which are held to the same. */
const OURS = /^\.\/(?:screen|heard|index|plain|inputs|many)\.js$|^\.\.\/catalogue\.js$/u
/** Of the language itself. `Object` and `Array` only by these members. */
const GLOBALS = new Set(['undefined', 'NaN', 'Infinity', 'Number', 'String', 'Boolean', 'BigInt', 'Math', 'Map', 'Set', 'Array', 'Object'])
const MEMBERS: Readonly<Record<string, readonly string[]>> = { Object: ['entries', 'keys', 'values'], Array: ['from', 'isArray'] }
/** Somebody has to do something for these. `onFocus`, `onLoad`, `onScroll` and others come by themselves. */
const GESTURES = new Set(['onPress', 'onClick', 'onChange', 'onAction', 'onRowAction', 'onSelectionChange', 'onExpandedChange', 'onOpenChange', 'onSortChange', 'onKeyDown', 'onClose', 'onRootDrop', 'onReorder'])
/** Names by which a component's insides are exchanged, or by which one gets from a value to the page or to what makes code. */
const NAMES = new Set(['ref', 'dangerouslySetInnerHTML', 'innerHTML', 'outerHTML', 'srcDoc', 'component', 'components', 'slots', 'container', 'portalContainer', 'UNSTABLE_portalContainer', 'constructor', 'prototype', '__proto__',
  'ownerDocument', 'defaultView', 'nativeEvent', 'arguments', '__defineGetter__', '__defineSetter__', '__lookupGetter__', '__lookupSetter__'])
const TAGS = new Set(['div', 'span', 'p', 'h1', 'h2', 'h3', 'ul', 'ol', 'li', 'small', 'strong', 'code', 'main', 'section', 'header', 'figure', 'figcaption', 'button', 'svg', 'path', 'line', 'polyline'])

export interface Crossing { readonly file: string; readonly line: number; readonly why: string }

/** What in these files crosses the boundary. `program` has them and all that they import, and has passed TypeScript's own check. */
export function crossings(program: ts.Program, files: readonly string[]): Crossing[] {
  const types = program.getTypeChecker(), out: Crossing[] = []
  for (const name of files) {
    const file = program.getSourceFile(name)
    if (!file) throw new Error(`${name} isn't in the program`)
    const errors = [...program.getSyntacticDiagnostics(file), ...program.getSemanticDiagnostics(file)]
    const refuse = (node: ts.Node, why: string) => { out.push({ file: name, line: file.getLineAndCharacterOfPosition(node.getStart(file)).line + 1, why }) }
    if (errors.length > 0) { refuse(file, `it doesn't pass TypeScript: ${ts.flattenDiagnosticMessageText(errors[0]!.messageText, ' ')}`); continue }
    if (/@ts-(?:ignore|expect-error|nocheck)/u.test(file.text)) refuse(file, 'it switches TypeScript off')
    const speaks = speakersOf(file, types), dom = domOf(program, types)
    const see = (node: ts.Node): void => {
      if (ts.isImportDeclaration(node)) return imports(node, refuse)
      if (ts.isTypeNode(node)) { if (!ts.isExpressionWithTypeArguments(node)) hides(node); return }
      if (ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node)) return
      if (ts.isImportEqualsDeclaration(node) || (ts.isExportDeclaration(node) && node.moduleSpecifier)) refuse(node, 'it takes in a module in another way than by the names it uses')
      if (ts.isMetaProperty(node) || node.kind === ts.SyntaxKind.ImportKeyword || node.kind === ts.SyntaxKind.ThisKeyword || ts.isClassLike(node) || ts.isWithStatement(node) || ts.isDeleteExpression(node)) refuse(node, `it uses ${node.getText(file).slice(0, 24)}`)
      if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
        const from = types.getTypeAtLocation(node.expression)
        if ((from.flags & ts.TypeFlags.Unknown) !== 0 || dom.leads(from)) refuse(node, `it says of ${node.expression.getText(file)} what TypeScript can't know`)
      }
      if (ts.isIdentifier(node)) identifier(node)
      if (ts.isStringLiteralLike(node) && NAMES.has(node.text) && !ts.isJsxAttribute(node.parent)) refuse(node, `it names ${node.text}`)
      if (ts.isComputedPropertyName(node) && !types.getTypeAtLocation(node.expression).isStringLiteral()) refuse(node, 'it makes a property whose name is known only as it runs')
      if (ts.isObjectBindingPattern(node) && dom.leads(types.getTypeAtLocation(node))) refuse(node, `it gets at the page by ${node.getText(file).slice(0, 40)}`)
      if (ts.isPropertyAssignment(node)) looks(node)
      if (ts.isElementAccessExpression(node)) {
        const key = types.getTypeAtLocation(node.argumentExpression), each = key.isUnion() ? key.types : [key]
        if (!each.every(k => k.isStringLiteral() || (k.flags & ts.TypeFlags.NumberLike) !== 0)) refuse(node, `it reads ${node.getText(file)} by a name that is known only as it runs`)
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment && !ts.isIdentifier(node.left)) refuse(node, `it changes ${node.left.getText(file)}`)
      if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(node.operator) && !ts.isIdentifier(node.operand)) refuse(node, `it changes ${node.operand.getText(file)}`)
      if ((ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) && /^[a-z]/u.test(node.tagName.getText(file)) && !TAGS.has(node.tagName.getText(file))) refuse(node, `it draws <${node.tagName.getText(file)}>`)
      if (ts.isJsxSpreadAttribute(node) && types.getIndexInfosOfType(types.getTypeAtLocation(node.expression)).length > 0) refuse(node, 'it hands on properties whose names are known only as it runs')
      if (ts.isExpression(node) && !isName(node) && !ts.isLiteralExpression(node)) expression(node)
      ts.forEachChild(node, see)
    }
    /** What a component looks like is its own affair, but not what others look like or whether they are seen. */
    const looks = ({ name, initializer }: ts.PropertyAssignment): void => {
      if (ts.isStringLiteralLike(name) && !/^[\w][\w./-]*$/u.test(name.text)) refuse(name, `it gives looks to others, by ${name.text}`)
      if (name.getText(file) === 'zIndex' || (name.getText(file) === 'position' && !(ts.isStringLiteralLike(initializer) && ['relative', 'absolute'].includes(initializer.text)))) refuse(name, 'it can lie over others')
    }
    const identifier = (node: ts.Identifier): void => {
      if (NAMES.has(node.text)) return refuse(node, `it uses ${node.text}`)
      if (node.text === 'say' && ts.isPropertyAccessExpression(node.parent)) return refuse(node, 'it takes `say` in another way than by name')
      const { parent } = node
      // Only the names by which something is reached at first, not those of members
      if (isName(node) && !(ts.isBindingElement(parent) && parent.name === node)) return
      if ((ts.isJsxOpeningElement(parent) || ts.isJsxClosingElement(parent) || ts.isJsxSelfClosingElement(parent)) && /^[a-z]/u.test(node.text)) return
      const symbol = ts.isShorthandPropertyAssignment(parent) ? types.getShorthandAssignmentValueSymbol(parent) : types.getSymbolAtLocation(node)
      if (node.text !== 'undefined' && !symbol) return refuse(node, `nobody knows what ${node.text} is`)
      if (symbol?.declarations?.some(d => d.getSourceFile() === file)) return
      if (!GLOBALS.has(node.text)) return refuse(node, `it uses ${node.text}`)
      const members = MEMBERS[node.text]
      if (members && !(ts.isPropertyAccessExpression(parent) && parent.expression === node && members.includes(parent.name.text))) refuse(parent, `it uses ${parent.getText(file).slice(0, 40)}`)
    }
    const expression = (node: ts.Expression): void => {
      const type = types.getTypeAtLocation(node), { parent } = node
      if ((type.flags & ts.TypeFlags.Any) !== 0 && !ts.isOmittedExpression(node)) return refuse(node, `TypeScript doesn't know what ${node.getText(file).slice(0, 40)} is`)
      // An event, an element or what holds one goes to the helpers alone (heard.ts), or stays as it is in a library's own props
      if (dom.leads(type) && !ts.isJsxSpreadAttribute(parent) && !(ts.isParameter(parent) && parent.name === (node as ts.Node)) && !(ts.isCallExpression(parent) && parent.arguments.includes(node) && helper(parent.expression))) refuse(node, `it gets at the page by ${node.getText(file).slice(0, 40)}`)
      if (types.getPropertyOfType(type, 'say') && !ts.isJsxSpreadAttribute(parent) && !(ts.isVariableDeclaration(parent) && ts.isObjectBindingPattern(parent.name)) && !(ts.isParameter(parent) && parent.name === (node as ts.Node))) refuse(node, `it hands on all that it was given (${node.getText(file).slice(0, 40)})`)
      if (ts.isIdentifier(node) && speaks.has(types.getSymbolAtLocation(node)!) && !mayStand(node, speaks, types)) refuse(node, `it can say something (${node.text}) without anybody doing anything`)
    }
    /** A type that somebody wrote for a value may not hide that it is an event or an element. */
    const hides = (node: ts.TypeNode): void => {
      const type = types.getTypeFromTypeNode(node), { parent } = node
      if ((type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) !== 0) return refuse(node, `it calls something ${node.getText(file)}`)
      // Elsewhere the value itself has been judged already
      if (ts.isParameter(parent) && dom.fits(type)) refuse(node, `an event or an element would be ${node.getText(file).slice(0, 60)}, too`)
    }
    const helper = (called: ts.Expression): boolean => types.getSymbolAtLocation(called)?.declarations?.some(d => ts.isImportSpecifier(d) && (d.parent.parent.parent.moduleSpecifier as ts.StringLiteral).text === './heard.js') === true
    see(file)
  }
  return out.filter((c, i) => out.findIndex(d => d.file === c.file && d.line === c.line && d.why === c.why) === i)
}

function imports(node: ts.ImportDeclaration, refuse: (node: ts.Node, why: string) => void): void {
  const from = (node.moduleSpecifier as ts.StringLiteral).text, clause = node.importClause
  if (clause?.isTypeOnly) return
  if (OURS.test(from) && clause) return
  const names = TRUSTED[from]
  if (!names) return refuse(node, `it uses ${from}, which isn't among the trusted libraries`)
  if (!clause || clause.name || !clause.namedBindings || !ts.isNamedImports(clause.namedBindings)) return refuse(node, `it takes in ${from} in another way than by the names it uses`)
  for (const e of clause.namedBindings.elements) if (!e.isTypeOnly && !names.includes((e.propertyName ?? e.name).text)) refuse(e, `it uses ${(e.propertyName ?? e.name).text} of ${from}, which isn't among what is trusted of it`)
}

/** By these an event leads to an element. */
const WAYS = ['target', 'currentTarget', 'view', 'relatedTarget', 'current']
/** Which types lead to the page: elements, windows and events, and what has one of these in it. */
function domOf(program: ts.Program, types: ts.TypeChecker) {
  const roots = new Set(['EventTarget', 'Event', 'SyntheticEvent', 'BaseSyntheticEvent']), memo = new Map<ts.Type, boolean>(), known = new Map<string, ts.Type>()
  for (const file of program.getSourceFiles()) if (/lib\.dom\.d\.ts$/u.test(file.fileName)) for (const s of file.statements) if (ts.isInterfaceDeclaration(s) && ['HTMLInputElement', 'KeyboardEvent', 'MouseEvent', 'Window', 'Document'].includes(s.name.text)) known.set(s.name.text, types.getTypeAtLocation(s.name))
  if (known.size !== 5) throw new Error('The program has no types of the browser')
  const isRoot = (t: ts.Type): boolean => (t.symbol !== undefined && roots.has(t.symbol.name)) || (t.isClassOrInterface() && types.getBaseTypes(t).some(isRoot))
    || ((t as ts.TypeReference).target !== undefined && (t as ts.TypeReference).target !== t && isRoot((t as ts.TypeReference).target))
  const leads = (type: ts.Type): boolean => {
    const was = memo.get(type)
    if (was !== undefined) return was
    memo.set(type, false)
    const is = type.isUnionOrIntersection() ? type.types.some(leads) : (type.flags & ts.TypeFlags.Object) !== 0 && (isRoot(type)
      // One step in is enough: to go on from there, the code has to have that value, which is then judged by itself
      || (type.getCallSignatures().length === 0 && types.getPropertiesOfType(type).some(p => WAYS.includes(p.name) && [types.getTypeOfSymbol(p)].flatMap(t => (t.isUnion() ? t.types : [t])).some(isRoot))))
    memo.set(type, is)
    return is
  }
  const fits = (type: ts.Type): boolean => types.getPropertiesOfType(type).some(p => WAYS.includes(p.name)) || (type.flags & (ts.TypeFlags.Object | ts.TypeFlags.NonPrimitive | ts.TypeFlags.Union | ts.TypeFlags.Intersection)) !== 0 && [...known.values()].some(d => types.isTypeAssignableTo(d, type))
  return { leads, fits }
}

/** A name that is written for something, where no value is read. */
function isName(node: ts.Node): boolean {
  const { parent } = node
  if (!ts.isIdentifier(node)) return false
  if (ts.isJsxOpeningElement(parent) || ts.isJsxClosingElement(parent) || ts.isJsxSelfClosingElement(parent)) return /^[a-z]/u.test(node.text)
  return (ts.isPropertyAccessExpression(parent) && parent.name === node) || ts.isJsxAttribute(parent) || ts.isBindingElement(parent) && (parent.propertyName === node || parent.name === node)
    || ((ts.isPropertyAssignment(parent) || ts.isMethodDeclaration(parent) || ts.isVariableDeclaration(parent) || ts.isFunctionLike(parent) || ts.isParameter(parent)) && parent.name === node)
}

type Named = ts.VariableDeclaration & { readonly name: ts.Identifier }
const isFunction = (n: ts.Node | undefined): n is ts.ArrowFunction | ts.FunctionExpression => n !== undefined && (ts.isArrowFunction(n) || ts.isFunctionExpression(n))
/** `say`, by whatever name a component got it, and each function of its own that says something. */
function speakersOf(file: ts.SourceFile, types: ts.TypeChecker): ReadonlySet<ts.Symbol> {
  const speaks = new Set<ts.Symbol>(), functions: Named[] = []
  const find = (node: ts.Node): void => {
    if (ts.isBindingElement(node) && (node.propertyName ?? node.name).getText(file) === 'say') { const s = types.getSymbolAtLocation(node.name); if (s) speaks.add(s) }
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && isFunction(node.initializer)) functions.push(node as Named)
    ts.forEachChild(node, find)
  }
  find(file)
  // What a component of this file is handed that speaks, by the name it has there
  for (let before = -1; before !== speaks.size;) {
    before = speaks.size
    for (const f of functions) if (uses(f.initializer!, speaks, types, /^[A-Z]/u.test(f.name.text))) speaks.add(types.getSymbolAtLocation(f.name)!)
    const hand = (node: ts.Node): void => {
      if (ts.isJsxAttribute(node) && node.initializer && ts.isJsxExpression(node.initializer) && node.initializer.expression && uses(node.initializer.expression, speaks, types, false)) {
        const drawn = types.getSymbolAtLocation(node.parent.parent.tagName), made = drawn?.valueDeclaration, prop = node.name.getText(file)
        const taken = made && ts.isVariableDeclaration(made) && isFunction(made.initializer) ? made.initializer.parameters[0]?.name : made && ts.isFunctionDeclaration(made) ? made.parameters[0]?.name : undefined
        if (taken && ts.isObjectBindingPattern(taken)) for (const e of taken.elements) if ((e.propertyName ?? e.name).getText(file) === prop) { const s = types.getSymbolAtLocation(e.name); if (s) speaks.add(s) }
      }
      ts.forEachChild(node, hand)
    }
    hand(file)
  }
  return speaks
}
/** Whether a speaker is in there. `drawn`: for a component, whose handlers speak only when somebody does something. */
function uses(node: ts.Node, speaks: ReadonlySet<ts.Symbol>, types: ts.TypeChecker, drawn: boolean): boolean {
  if (drawn) return false
  let found = false
  const see = (n: ts.Node): void => { if (ts.isIdentifier(n) && speaks.has(types.getSymbolAtLocation(n)!) && !(ts.isBindingElement(n.parent) && n.parent.name === n)) found = true; if (!found) ts.forEachChild(n, see) }
  see(node)
  return found
}
/** A speaker may be called in the answer to a gesture or in another speaker, and be that answer. It may not be kept, so that nothing else can call it later. */
function mayStand(node: ts.Identifier, speaks: ReadonlySet<ts.Symbol>, types: ts.TypeChecker): boolean {
  if (ts.isBindingElement(node.parent) || (ts.isVariableDeclaration(node.parent) && node.parent.name === node)) return true
  const isLocal = (tag: ts.Node): boolean => types.getSymbolAtLocation(tag)?.valueDeclaration?.getSourceFile() === node.getSourceFile()
  /** Whether this function, or this name of one, is what a gesture calls. A component of the same file has it as a speaker again (`hand`). */
  const answers = (at: ts.Node): boolean => {
    const { parent } = at
    if (ts.isJsxExpression(parent) && ts.isJsxAttribute(parent.parent)) return GESTURES.has(parent.parent.name.getText()) || isLocal(parent.parent.parent.parent.tagName)
    // As a property of what a library's function is given, such as `useDragAndDrop({ onRootDrop })`
    const member = ts.isMethodDeclaration(at) ? at : ts.isPropertyAssignment(parent) && parent.initializer === at ? parent : null
    if (!member || !GESTURES.has(member.name.getText()) || !ts.isCallExpression(member.parent.parent)) return false
    return types.getSymbolAtLocation(member.parent.parent.expression)?.declarations?.every(d => ts.isImportSpecifier(d) && (d.parent.parent.parent.moduleSpecifier as ts.StringLiteral).text in TRUSTED) === true
  }
  if (!(ts.isCallExpression(node.parent) && node.parent.expression === node)) return answers(node)
  for (let at: ts.Node = node; at.parent; at = at.parent) if (isFunction(at) || ts.isMethodDeclaration(at) || ts.isFunctionDeclaration(at)) {
    return (ts.isVariableDeclaration(at.parent) && speaks.has(types.getSymbolAtLocation(at.parent.name)!)) || (!ts.isFunctionDeclaration(at) && answers(at))
  }
  return false
}
