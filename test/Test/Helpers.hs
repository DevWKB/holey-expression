{-# LANGUAGE TypeApplications #-}

{- |
Module      : Helpers
Description : Helpers shared by the specs
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com
-}
module Test.Helpers (
    UnitTest (..),
    test_case,
    testParser,
    testParseFile,
    parseTest,
    testParseHExp,
    occurrences,
    chunkTexts,
    expParts,
    shrinkSchema,
    isEmptyPart,
    shrinkPart,

    -- * Filling folds
    observeFold,
    observePieces,
    textsMayRead,
    chunksMayRead,
    rejectZFold,
    endsBeforeNonDigits,
    ForbiddenCharacters (..),
    forbidNothing,
    forbidZ,
    shrinkForbidden,
    firstForbidden,
    rejectForbidden,
    delimitedFold,
    schemaPieces,
    delimiters,
    holeDelimiter,
    undelimitedHoles,
    delimitedFolds,
    guardedFold,
    firstPrefixFold,
    PrefixEnd (..),
    prefixFoldOf,
    prefixTestTables,
    allPrefixes,
    MachineReading (..),
    MachineStop (..),
    RandomLawfulFold (..),
    LawfulStop (..),
    TextReadFamily (..),
    lawfulFoldOf,
    lawfulFoldTables,
    ChunkMachineState,
    chunkMachineFoldOf,
    chunkMachineResult,
    chunkMachineRejection,
    chunkMachinePrefixStates,
    keepingFoldOf,
    heldFoldOf,
    growingReasons,
    textReadOutputs,
    RandomChunksFold (..),
    randomChunksFoldOf,
    randomChunksFoldTables,
    agreeingUntilEnded,

    -- * Random machines
    RandomMachine (..),
    machineFold,
    machineFoldWith,
    machineStepOn,
    machineResult,
    machineRejection,
    machinePrefixStates,
    machineStateRecurs,
    machineTables,

    -- * Matcher views
    ViewKind (..),
    RandomFold (..),
    randomFoldOf,
    randomFoldTables,
    rejectingAlways,
    keepingRandomFoldOf,
    holdingRandomFoldOf,
    feedPieces,
    feedAll,
    delimitedOrRandom,
    holeChoiceTables,
    describeRandomFold,
    genReachableRendering,
    MatchInputSource (..),
    MatchRun (..),
    genMatchRun,
    shrinkMatchRun,
    matchRunFolds,
    matchRunResult,
    matchRunTables,
    runHasRandomFold,
    MatchedView (..),
    ViewOrigin (..),
    genWithViews,
    shrinkWithViews,
    viewMatchFolds,
    matchedViewOf,
    viewOriginTables,
    firstEmptyAmbiguous,
    hasEmptyRun,
    markedOccurrences,

    -- * Hole indices and kinds
    Kind (..),
    kindOf,
    hasPluggedHole,
    renameIndices,
    KindChange (..),
    changeKind,
) where

{- FOURMOLU_DISABLE -}
import Data.Char                  (isDigit)
import Data.Either                (isRight)
import Data.Either.Extra          (eitherToMaybe)
import Data.Foldable              (toList)
import Data.HoleyExp.HExpInternal (FillingFold (..),
                                   HExp (HExp),
                                   HoleProps (MkHProps),
                                   IHExp (IChunk, ICompose),
                                   endedFold,
                                   foldChunks,
                                   holeRuns,
                                   rejectedFold)
import Data.HoleyExp.Text         (FilledAs (FilledAsPlugged),
                                   HExp (Chunk, Compose),
                                   HoleIndex,
                                   IncResult,
                                   Parser,
                                   Text,
                                   ambiguousHoles,
                                   empty,
                                   emptyHoles,
                                   feedIncremental,
                                   filled,
                                   finishIncremental,
                                   foldFilling,
                                   hExpParser,
                                   incPrefix,
                                   fillingInHole,
                                   holePlug,
                                   incSchema,
                                   matchIncrementalWith,
                                   naturalFold,
                                   plugged,
                                   pluggedHoles,
                                   renderWith)
import Data.List                  (find,
                                   inits,
                                   nub,
                                   sort)
import Data.List.NonEmpty         qualified as NE
import Data.Maybe                 (fromMaybe,
                                   isJust,
                                   listToMaybe,
                                   mapMaybe)
import Data.NatMap                qualified as NatMap
import Data.NatSet                qualified as NatSet
import Data.Set                   (Set)
import Data.Set                   qualified as Set
import Data.Text                  qualified as DT
import Data.Tuple.Extra           (fst3,
                                   snd3,
                                   thd3)
import Numeric.Natural            (Natural)
import Test.Hspec
import Test.QuickCheck            (Arbitrary (arbitrary, shrink),
                                   CoArbitrary,
                                   Gen,
                                   choose,
                                   frequency,
                                   getSize,
                                   oneof,
                                   shrinkList,
                                   suchThat)
import Test.QuickCheck.HExp       (atRandomSize,
                                   genReachable)
import Test.QuickCheckHelpers     (RandomFunction,
                                   applyRandom,
                                   genAnyText,
                                   genRandomFunction,
                                   genSplits,
                                   randomTableOn)
import Text.Megaparsec            (ParseErrorBundle,
                                   Parsec,
                                   ParsecT,
                                   parse)
{- FOURMOLU_ENABLE -}

-- | The type of a unit test corresponds to a pair of an output value and an
-- expected result.
data UnitTest a = UnitTest
    { test_output :: a
    -- ^ Output of a computation
    , test_result :: a
    -- ^ Expected result of the test
    }

-- | What a parser reads from the start of a text, or 'Nothing' when it
-- fails.
parseTest :: Parsec customError Text result -> Text -> Maybe result
parseTest parser = eitherToMaybe . parse parser ""

-- | The parser of expressions with t'Text' fillings.
testParseHExp :: Parser (HExp Text Text)
testParseHExp = hExpParser

testParser
    :: (ParsecT e t m a -> t -> Either (ParseErrorBundle t e) a)
    -> ParsecT e t m a
    -> t
    -> Maybe a
testParser runParser p = eitherToMaybe . runParser p

-- | Simply, did it parse?
testParseFile
    :: (ParsecT e t m a -> t -> Either (ParseErrorBundle t e) a)
    -> ParsecT e t m a
    -> t
    -> UnitTest Bool
testParseFile runParser p t =
    UnitTest
        { test_output = isJust $ testParser runParser p t
        , test_result = True
        }

test_case
    :: (Show a, Eq a)
    => String
    -> UnitTest a
    -> SpecWith ()
test_case label t = it label $ (test_output t) `shouldBe` (test_result t)

-- | Every hole index of an expression, in order.
occurrences :: HExp Text Text -> [HoleIndex]
occurrences (Compose _ hs t) = toList hs <> occurrences t
occurrences _ = []

-- | Every chunk of an expression, in order, including empty ones.
chunkTexts :: HExp Text Text -> [Text]
chunkTexts (Compose c _ t) = c : chunkTexts t
chunkTexts (Chunk c) = [c]

-- | The parts of an expression, in reading order: each chunk, the empty
-- ones too, and each occurrence of a hole, with its kind in the whole
-- expression. Their composition is the expression, when its props define
-- every hole: an undefined hole's part is the empty expression. Linear in
-- the structure, times the number of empty holes ('kindOf').
expParts :: HExp Text Text -> [HExp Text Text]
expParts expression = partsFrom expression
  where
    -- The parts of the expression from one of its chunks on.
    partsFrom :: HExp Text Text -> [HExp Text Text]
    partsFrom (Compose chunkText holeRun expAfter) =
        Chunk chunkText : map holePart (toList holeRun) <> partsFrom expAfter
    partsFrom (Chunk chunkText) = [Chunk chunkText]

    -- A hole alone, with its kind in the whole expression.
    holePart :: HoleIndex -> HExp Text Text
    holePart hole = case kindOf expression hole of
        KEmpty -> empty hole
        KFilled filling -> filled hole filling
        KPlugged filling -> plugged hole filling
        KUndef -> mempty

-- | Smaller expressions: a part dropped ('expParts'), a chunk shortened, or
-- a hole's filling shortened. Indices are kept, so each hole keeps the fold
-- a test gives its index. None is equal to the expression, so shrinking
-- ends.
shrinkSchema :: HExp Text Text -> [HExp Text Text]
shrinkSchema expSchema =
    map mconcat (shrinkList shrinkPart partsNotEmpty)
        -- The last occurrence of a repeated hole decides its filling, so a
        -- filling shortened in an earlier part would change nothing.
        <> [ changeKind hole kindChange expSchema
           | hole <- nub (occurrences expSchema)
           , kindChange <- shorterFilling (kindOf expSchema hole)
           ]
  where
    -- The parts with an effect: dropping an empty chunk changes nothing.
    partsNotEmpty :: [HExp Text Text]
    partsNotEmpty = filter (not . isEmptyPart) (expParts expSchema)

    -- The changes that shrink the filling a hole has.
    shorterFilling :: Kind -> [KindChange Text]
    shorterFilling (KFilled filling) = AlsoFilled <$> shrink filling
    shorterFilling (KPlugged filling) = AlsoPlugged <$> shrink filling
    shorterFilling _ = []

-- | Whether a part ('expParts') is a chunk of the empty text.
isEmptyPart :: HExp Text Text -> Bool
isEmptyPart (Chunk chunkText) = DT.null chunkText
isEmptyPart _ = False

-- | A part ('expParts') made smaller on its own: a chunk's text shrunk. A
-- hole has nothing to shrink on its own.
shrinkPart :: HExp Text Text -> [HExp Text Text]
shrinkPart (Chunk chunkText) = Chunk <$> shrink chunkText
shrinkPart _ = []

-- | What a fold has made of the text it has read: its filling so far, why
-- it rejects the filling, if it does, and where it has ended, if it has.
observeFold
    :: FillingFold filling
    -> (Either Text filling, Maybe Text, Maybe (filling, Text))
observeFold holeFold =
    (fillingSoFar holeFold, fillingRejected holeFold, fillingEnded holeFold)

-- | What a fold shows before any text, and after each piece in turn, as
-- 'observeFold' shows it: one entry more than there are pieces.
observePieces
    :: FillingFold filling
    -> [Text]
    -> [(Either Text filling, Maybe Text, Maybe (filling, Text))]
observePieces holeFold pieces =
    map observeFold (scanl foldMore holeFold pieces)

-- | The texts a fold may have read, reading the pieces in turn: from the
-- start of their text and, given a separator, from just after each
-- separator in it; and from each such start, up to every end of a piece,
-- every separator and every character after a separator, from there on. A
-- fold of the whole input reads those from the start that end at an end of
-- a piece; an item of 'Data.HoleyExp.FillingFolds.listFold', or a part of
-- 'Data.HoleyExp.FillingFolds.pairFold', reads some of the others. With s
-- starts and e ends, there are O(s·e) texts.
textsMayRead :: Maybe Char -> [Text] -> [Text]
textsMayRead maybeSeparator pieces =
    [ DT.take (endPosition - startPosition) (DT.drop startPosition wholeText)
    | startPosition <- startPositions maybeSeparator pieces
    , endPosition <- endPositions
    , endPosition >= startPosition
    ]
  where
    -- The pieces' text.
    wholeText :: Text
    wholeText = DT.concat pieces

    -- Where a text read may end: the start, the end of each piece, each
    -- separator, and each character after one.
    endPositions :: [Int]
    endPositions =
        sort . nub $
            scanl (+) 0 (map DT.length pieces)
                <> concatMap
                    (\position -> [position, position + 1])
                    (separatorPositions maybeSeparator wholeText)

-- | The lists of chunks a fold may have read, reading the pieces in turn:
-- from each start 'textsMayRead' gives, the pieces from there, the first
-- of them cut at the start, and each list of them from the first. A fold
-- of the whole input reads those from the start. Inside
-- 'Data.HoleyExp.FillingFolds.listFold' or
-- 'Data.HoleyExp.FillingFolds.pairFold', a fold may also be given a piece
-- cut at a separator, which these lists don't hold.
chunksMayRead :: Maybe Char -> [Text] -> [[Text]]
chunksMayRead maybeSeparator pieces =
    concatMap
        (\startPosition -> inits (piecesFrom startPosition pieces))
        (startPositions maybeSeparator pieces)
  where
    -- The pieces from a position on, the first of them cut there.
    piecesFrom :: Int -> [Text] -> [Text]
    piecesFrom _ [] = []
    piecesFrom toSkip (piece : laterPieces)
        | toSkip >= DT.length piece && not (null laterPieces) =
            piecesFrom (toSkip - DT.length piece) laterPieces
        | otherwise = DT.drop toSkip piece : laterPieces

-- | Where a fold may start reading the pieces' text: at its start, and,
-- given a separator, just after each separator in it.
startPositions :: Maybe Char -> [Text] -> [Int]
startPositions maybeSeparator pieces =
    0 : map (+ 1) (separatorPositions maybeSeparator (DT.concat pieces))

-- | The positions of the separator in a text, if a separator is given.
separatorPositions :: Maybe Char -> Text -> [Int]
separatorPositions maybeSeparator text =
    [ position
    | (position, character) <- zip [0 ..] (DT.unpack text)
    , Just character == maybeSeparator
    ]

-- | The fold of @'rejectForbidden' 'forbidZ'@ that rejects the filling for
-- good at its first @z@. Its state is the chunks read so far in reverse, or
-- 'Nothing' once rejected, so it reads a chunk at a time with the internal
-- 'foldChunks'.
rejectZFold :: FillingFold Text
rejectZFold = foldChunks readChunk result rejection (Just [])
  where
    -- Keep the chunk, or reject at a z; a rejected state stays as it is.
    readChunk :: Maybe [Text] -> Text -> Maybe [Text]
    readChunk chunks chunk
        | "z" `DT.isInfixOf` chunk = Nothing
        | otherwise = (chunk :) <$> chunks

    -- The text read, or the reason once rejected.
    result :: Maybe [Text] -> Either Text Text
    result = maybe (Left "z") (Right . DT.concat . reverse)

    -- A state is rejected once a z has come.
    rejection :: Maybe [Text] -> Maybe Text
    rejection = maybe (Just "z") (const Nothing)

-- | 'naturalFold', except at a first chunk that begins with a character
-- other than a digit: there it has ended at the empty text with 0, handing
-- back the chunk, and the next chunk it reads makes it reject. Read whole,
-- it shows a filling only where 'naturalFold' does, so it holds its
-- fillings; but its end rejects on reading on, which breaks "an end is
-- final", so it is not lawful. A test fold for a combinator that reads an
-- ended part on in a second chunk.
endsBeforeNonDigits :: FillingFold Natural
endsBeforeNonDigits = naturalFold{foldMore = firstChunk}
  where
    -- The fold, having read its first chunk.
    firstChunk :: Text -> FillingFold Natural
    firstChunk chunkText = case DT.uncons chunkText of
        Just (character, _)
            | not (isDigit character) -> endedAtStart chunkText
        _ -> foldMore naturalFold chunkText

    -- The fold ended at the empty text, handing back the text read; it
    -- rejects whatever it reads next.
    endedAtStart :: Text -> FillingFold Natural
    endedAtStart handedBack =
        FillingFold
            { fillingSoFar = Left "a non-digit"
            , fillingRejected = Nothing
            , fillingEnded = Just (0, handedBack)
            , foldMore = const (rejectedFold "read on after its end")
            }

-- | The characters that the tests' delimited fold forbids in a filling.
-- It rejects a filling at its first forbidden character, with that
-- character as the reason. A longer text that starts with the filling has
-- the same first forbidden character, so the rejection keeps its reason as
-- the text grows, and the fold is lawful. With no character forbidden, the
-- fold never rejects.
newtype ForbiddenCharacters = ForbiddenCharacters Text
    deriving (Show)

-- | No character is forbidden: the fold never rejects.
forbidNothing :: ForbiddenCharacters
forbidNothing = ForbiddenCharacters ""

-- | Fewer forbidden characters, or simpler ones.
shrinkForbidden :: ForbiddenCharacters -> [ForbiddenCharacters]
shrinkForbidden (ForbiddenCharacters forbiddenText) =
    ForbiddenCharacters <$> shrink forbiddenText

-- | The z is forbidden, with the reason @"z"@.
forbidZ :: ForbiddenCharacters
forbidZ = ForbiddenCharacters "z"

-- | The first forbidden character of a text, as the reason a filling
-- holding it is rejected; 'Nothing' when the text holds none. O(n·m) for a
-- text of n characters and m forbidden ones.
firstForbidden :: ForbiddenCharacters -> Text -> Maybe Text
firstForbidden (ForbiddenCharacters forbiddenText) =
    fmap DT.singleton . DT.find (`DT.elem` forbiddenText)

-- | A whole-text parser that accepts a text with no forbidden character,
-- and rejects any other text with its first forbidden character: the
-- check that the delimited fold forbidding the same characters makes as it
-- reads.
rejectForbidden :: ForbiddenCharacters -> Text -> Either Text Text
rejectForbidden forbidden filling =
    maybe (Right filling) Left (firstForbidden forbidden filling)

-- | Any text up to the first occurrence of the delimiter, where the fold
-- ends, handing back the delimiter and what follows it; with the empty
-- delimiter, any text. It rejects as soon as the text known to be filling
-- (not a possible start of the delimiter) holds a forbidden character,
-- with the first one as the reason. A test fold for schemas whose fillings
-- stop at their delimiter.
delimitedFold :: ForbiddenCharacters -> Text -> FillingFold Text
delimitedFold forbidden delimiterText =
    readFrom DT.empty
  where
    -- The fold after reading the given text.
    readFrom :: Text -> FillingFold Text
    readFrom textSoFar
        | Just reason <- firstForbidden forbidden certain =
            rejectedFold reason
        | not (DT.null delimiterText)
        , not (DT.null fromDelimiter) =
            endedFold
                beforeDelimiter
                (Left "read past the delimiter")
                [fromDelimiter]
        | otherwise =
            FillingFold
                { fillingSoFar = Right textSoFar
                , fillingRejected = Nothing
                , fillingEnded = Nothing
                , foldMore = readFrom . (textSoFar <>)
                }
      where
        -- The text before the delimiter's first occurrence, and the text
        -- from it on (empty when the delimiter hasn't occurred).
        beforeDelimiter, fromDelimiter :: Text
        (beforeDelimiter, fromDelimiter)
            | DT.null delimiterText = (textSoFar, DT.empty)
            | otherwise = DT.breakOn delimiterText textSoFar

        -- The filling: the text before the delimiter, or the text read but
        -- its longest suffix that may start the delimiter.
        certain :: Text
        certain
            | not (DT.null fromDelimiter) = beforeDelimiter
            | otherwise = DT.dropEnd heldBack textSoFar

        -- The length of the longest suffix of the text read that is a
        -- proper prefix of the delimiter.
        heldBack :: Int
        heldBack =
            fromMaybe 0 $
                find
                    ( \suffixLength ->
                        DT.takeEnd suffixLength textSoFar
                            `DT.isPrefixOf` delimiterText
                    )
                    [longest, longest - 1 .. 1]

        -- The longest suffix that may be held back.
        longest :: Int
        longest = min (DT.length delimiterText - 1) (DT.length textSoFar)

-- | A schema's pieces in reading order: each chunk, and each filled or
-- plugged hole, as its text (an undefined hole as the empty text), and
-- each empty hole as its index.
schemaPieces :: HExp Text Text -> [Either HoleIndex Text]
schemaPieces expSchema = piecesOf expSchema
  where
    -- The pieces of a part of the schema, from its first chunk on.
    piecesOf :: HExp Text Text -> [Either HoleIndex Text]
    piecesOf (Compose chunkText runHoles expRest) =
        Right chunkText : map piece (toList runHoles) <> piecesOf expRest
    piecesOf (Chunk chunkText) = [Right chunkText]

    -- A hole as a piece, by its kind in the whole schema.
    piece :: HoleIndex -> Either HoleIndex Text
    piece hole = case kindOf expSchema hole of
        KEmpty -> Left hole
        KFilled fillingText -> Right fillingText
        KPlugged fillingText -> Right fillingText
        KUndef -> Right ""

-- | Each empty hole with its delimiter: the first non-empty literal after
-- it, or the empty text at the end. Independent of the library's own.
delimiters :: HExp Text Text -> [(HoleIndex, Text)]
delimiters expSchema = go (schemaPieces expSchema)
  where
    -- Each empty hole among the pieces, with its delimiter.
    go :: [Either HoleIndex Text] -> [(HoleIndex, Text)]
    go (Left hole : laterPieces) = (hole, next laterPieces) : go laterPieces
    go (Right _ : laterPieces) = go laterPieces
    go [] = []

    -- The first non-empty text before the next empty hole, if any.
    next :: [Either HoleIndex Text] -> Text
    next laterPieces =
        case [ literalText
             | Right literalText <- takeWhile isRight laterPieces
             , not (DT.null literalText)
             ] of
            (literalText : _) -> literalText
            [] -> ""

-- | The delimiter of a hole's first occurrence ('delimiters'): the empty
-- text for a hole with none, or with no empty occurrence. Costs one pass
-- over the schema's pieces up to that occurrence.
holeDelimiter :: HExp Text Text -> HoleIndex -> Text
holeDelimiter expSchema hole =
    fromMaybe "" (lookup hole (delimiters expSchema))

-- | The holes with an empty occurrence that another empty hole follows with
-- no text between, in order: a match can't tell where they end. The last
-- empty hole ends with the input. Independent of the library's
-- 'ambiguousHoles'.
undelimitedHoles :: HExp Text Text -> [HoleIndex]
undelimitedHoles expSchema =
    [ hole
    | ((hole, delimiterText), _) <- zip holesDelimited (drop 1 holesDelimited)
    , DT.null delimiterText
    ]
  where
    -- Each empty occurrence with its delimiter.
    holesDelimited :: [(HoleIndex, Text)]
    holesDelimited = delimiters expSchema

-- | Each empty hole of the schema read by 'delimitedFold' with the
-- forbidden characters, up to its delimiter.
delimitedFolds
    :: ForbiddenCharacters
    -> HExp Text Text
    -> HoleIndex
    -> FillingFold Text
delimitedFolds forbidden schema hole =
    delimitedFold forbidden (holeDelimiter schema hole)

-- | The fold, as long as every text it is fed satisfies the predicate;
-- fed any other text, it rejects for good with the guard reason. A test's
-- window on the texts a matcher feeds a fold, which no result shows.
-- Costs one predicate call per fed text.
guardedFold
    :: (Text -> Bool) -> Text -> FillingFold filling -> FillingFold filling
guardedFold isAllowedText guardReason innerFold =
    innerFold
        { foldMore = \fedText ->
            if isAllowedText fedText
                then
                    guardedFold
                        isAllowedText
                        guardReason
                        (foldMore innerFold fedText)
                else rejectedFold guardReason
        }

-- | A fold that ends at the shortest prefix of the text read that the
-- test accepts, the empty prefix included, with that prefix as its filling,
-- handing back the rest. Until then it reads on, its filling the text read
-- so far; it never rejects. A test fold that can end anywhere, at a
-- piece's end too, so with nothing handed back. Each new prefix is tested
-- once: O(n) per character for a test that reads the whole prefix.
firstPrefixFold :: (Text -> Bool) -> FillingFold Text
firstPrefixFold endsHere
    | endsHere DT.empty = endedFold DT.empty (Right DT.empty) []
    | otherwise = readOn DT.empty
  where
    -- The fold having read a text no prefix of which the test accepts.
    readOn :: Text -> FillingFold Text
    readOn textSoFar =
        FillingFold
            { fillingSoFar = Right textSoFar
            , fillingRejected = Nothing
            , fillingEnded = Nothing
            , foldMore = readMore textSoFar
            }

    -- The fold having read such a text and then more: ended at the first
    -- new prefix the test accepts, or reading on.
    readMore :: Text -> Text -> FillingFold Text
    readMore textSoFar moreText =
        case find (endsHere . prefixOf) [1 .. DT.length moreText] of
            Just count ->
                endedFold
                    (prefixOf count)
                    (Right (prefixOf count))
                    [DT.drop count moreText]
            Nothing -> readOn (textSoFar <> moreText)
      where
        -- The text read before, and the first characters of the more.
        prefixOf :: Int -> Text
        prefixOf count = textSoFar <> DT.take count moreText

-- | Whether 'firstPrefixFold' ends at a prefix: mostly not, so that its
-- fold reads several characters first.
data PrefixEnd
    = -- | The fold reads on past the prefix.
      PrefixReadsOn
    | -- | The fold ends at the prefix.
      PrefixEnds
    deriving (Eq, Show)

-- | Nine in ten prefixes read on, as the random machines' stops.
instance Arbitrary PrefixEnd where
    arbitrary = frequency [(9, pure PrefixReadsOn), (1, pure PrefixEnds)]

-- | The 'firstPrefixFold' of a random test of prefixes.
prefixFoldOf :: RandomFunction Text PrefixEnd -> FillingFold Text
prefixFoldOf prefixTest =
    firstPrefixFold ((== PrefixEnds) . applyRandom prefixTest)

-- | The table of a random test of prefixes at every prefix of each text
-- given, as 'prefixFoldOf' tests them.
prefixTestTables :: [Text] -> RandomFunction Text PrefixEnd -> [String]
prefixTestTables texts prefixTest =
    [ "the test, by the prefix: "
        <> randomTableOn prefixTest (allPrefixes texts)
    ]

-- | Every prefix of each text.
allPrefixes :: [Text] -> [Text]
allPrefixes = concatMap DT.inits

-- | What a random machine's state makes: a filling (the state itself),
-- or a reason it makes none yet.
data MachineReading
    = -- | The state makes a filling.
      ReadingComplete
    | -- | The state makes no filling yet, for this reason.
      ReadingIncomplete Text
    deriving (Show)

-- | Mostly complete readings, so that machines that stop can end.
instance Arbitrary MachineReading where
    arbitrary =
        frequency
            [ (3, pure ReadingComplete)
            , (1, ReadingIncomplete <$> genAnyText)
            ]

-- | Whether a random machine stops at a state: the state is rejected,
-- for a reason, and the fold ends at its longest complete reading or
-- rejects.
data MachineStop
    = -- | The machine reads on.
      MachineGoesOn
    | -- | The machine stops, for this reason.
      MachineStops Text
    deriving (Show)

-- | Rare stops, so that machines read texts of several characters.
instance Arbitrary MachineStop where
    arbitrary =
        frequency
            [ (9, pure MachineGoesOn)
            , (1, MachineStops <$> genAnyText)
            ]

-- | A random machine for 'foldFilling'; @state@ is its state type. Its
-- functions are QuickCheck's random functions, so every state it visits
-- converges: evaluating it finishes. The tests of 'foldFilling''s laws use
-- machines over 'Int': one state type stands for every machine whose
-- visited states converge (@cor:fold-filling-one-state-type@ in the
-- metatheory), because a machine's fold depends only on the states it
-- visits. At small sizes the step's values are small, so texts often
-- reach the same state.
data RandomMachine state = RandomMachine
    { machineStep :: RandomFunction (state, Char) state
    -- ^ The step on one character.
    , machineReading :: RandomFunction state MachineReading
    -- ^ Whether a state makes a filling (the state itself), or why not.
    , machineStop :: RandomFunction state MachineStop
    -- ^ Whether a state is rejected, and why.
    , machineStart :: state
    -- ^ The first state.
    }
    deriving (Show)

-- | Each field drawn by its own 'Arbitrary' instance.
instance
    (Arbitrary state, CoArbitrary state)
    => Arbitrary (RandomMachine state)
    where
    arbitrary :: Gen (RandomMachine state)
    arbitrary =
        RandomMachine <$> arbitrary <*> arbitrary <*> arbitrary <*> arbitrary

-- | The fold of a machine, built by 'foldFilling'. Its filling is the
-- state: by @cor:fold-filling-one-state-type@ in the metatheory, that
-- stands for any filling.
machineFold :: RandomMachine state -> FillingFold state
machineFold = machineFoldWith machineResult

-- | The fold of a machine, built by 'foldFilling', with what each state
-- makes given by the first argument.
machineFoldWith
    :: forall state
     . (RandomMachine state -> state -> Either Text state)
    -> RandomMachine state
    -> FillingFold state
machineFoldWith resultOf machine =
    foldFilling @state
        (machineStepOn machine)
        (resultOf machine)
        (machineRejection machine)
        (machineStart machine)

-- | The machine's step from a state on a character.
machineStepOn :: RandomMachine state -> state -> Char -> state
machineStepOn machine state character =
    applyRandom (machineStep machine) (state, character)

-- | What a state makes: itself, or why not.
machineResult :: RandomMachine state -> state -> Either Text state
machineResult machine state = case applyRandom (machineReading machine) state of
    ReadingComplete -> Right state
    ReadingIncomplete reason -> Left reason

-- | Why a state is rejected, if it is.
machineRejection :: RandomMachine state -> state -> Maybe Text
machineRejection machine state = case applyRandom (machineStop machine) state of
    MachineGoesOn -> Nothing
    MachineStops reason -> Just reason

-- | The model's step: a state that isn't rejected steps on the character,
-- and a rejected one stays as it is. Written apart from 'foldFilling''s
-- own, so that the model doesn't share its code.
machineReadUnlessRejected
    :: RandomMachine state -> state -> Char -> state
machineReadUnlessRejected machine state character
    | isJust (machineRejection machine state) = state
    | otherwise = machineStepOn machine state character

-- | Each prefix of the text, shortest first, with the state after it, by
-- the model: n + 1 of them for n characters.
machinePrefixStates
    :: RandomMachine state -> Text -> NE.NonEmpty (Text, state)
machinePrefixStates machine text =
    NE.zip
        (DT.initsNE text)
        ( NE.scanl
            (machineReadUnlessRejected machine)
            (machineStart machine)
            (DT.unpack text)
        )

-- | Whether two prefixes of the text, up to and including the first one
-- whose state the machine rejects, reach the same state, by the model: a
-- machine's fold then meets one state twice. O(n log n) for a text of n
-- characters, and it stops at the first repeat.
machineStateRecurs
    :: forall state. (Ord state) => RandomMachine state -> Text -> Bool
machineStateRecurs machine text = repeatsAfter Set.empty statesToRejection
  where
    -- The states after each prefix, shortest first, up to and including
    -- the first rejected one.
    statesToRejection :: [state]
    statesToRejection =
        let
            -- The states before the first rejected one, and the states
            -- from it on.
            unrejected, fromRejection :: [state]
            (unrejected, fromRejection) =
                break
                    (isJust . machineRejection machine)
                    (map snd (toList (machinePrefixStates machine text)))
         in
            unrejected <> take 1 fromRejection

    -- Whether a state of the list is among the states seen before it, or
    -- among the earlier states of the list.
    repeatsAfter :: Set state -> [state] -> Bool
    repeatsAfter _ [] = False
    repeatsAfter statesSeen (state : laterStates) =
        Set.member state statesSeen
            || repeatsAfter (Set.insert state statesSeen) laterStates

-- | The tables of a machine's random functions where it reads each text
-- given from its first state, as the model reads it: its step from each
-- state on the character after it, and what each state visited makes and
-- whether it is rejected. A rejected state doesn't step, so the step's
-- table may hold entries the fold never uses.
machineTables
    :: forall state
     . (Eq state, Show state)
    => [Text]
    -> RandomMachine state
    -> [String]
machineTables texts machine =
    [ "the step, by the state and the character: "
        <> randomTableOn (machineStep machine) steps
    , "the reading, by the state: "
        <> randomTableOn (machineReading machine) visitedStates
    , "the stop, by the state: "
        <> randomTableOn (machineStop machine) visitedStates
    ]
  where
    -- The states after each prefix of a text, shortest first.
    statesAlong :: Text -> [state]
    statesAlong text = map snd (toList (machinePrefixStates machine text))

    -- Each state visited along the texts.
    visitedStates :: [state]
    visitedStates = concatMap statesAlong texts

    -- Each state visited, with the character read after it.
    steps :: [(state, Char)]
    steps = concat [zip (statesAlong text) (DT.unpack text) | text <- texts]

-- | Which view of a match result.
data ViewKind
    = -- | The schema view, 'incSchema'.
      SchemaView
    | -- | The prefix view, 'incPrefix'.
      PrefixView
    deriving (Eq, Show)

-- | A fold's outputs as random functions of all the text it has read: its
-- filling so far, its rejection and its end. The fold it gives
-- ('randomFoldOf') need not be lawful.
data RandomFold = RandomFold
    { randomSoFar :: RandomFunction Text (Either Text Text)
    -- ^ The filling so far, or why there is none, by the text read.
    , randomRejected :: RandomFunction Text (Maybe Text)
    -- ^ Why the fold rejects, if it does, by the text read.
    , randomEnded :: RandomFunction Text (Maybe (Text, Text))
    -- ^ The filling and the text handed back, if the fold has ended, by
    -- the text read.
    }
    deriving (Show)

-- | Random functions for each output.
instance Arbitrary RandomFold where
    arbitrary = RandomFold <$> arbitrary <*> arbitrary <*> arbitrary

-- | The fold whose outputs are the random functions' values at all the
-- text it has read. It keeps that text, so each chunk costs its length to
-- append, and each output one call of a random function.
randomFoldOf :: RandomFold -> FillingFold Text
randomFoldOf randomFold =
    foldByTextRead
        (applyRandom (randomSoFar randomFold))
        (applyRandom (randomRejected randomFold))
        (applyRandom (randomEnded randomFold))
        ""

-- | The tables of a random fold's functions at the texts read given.
randomFoldTables :: [Text] -> RandomFold -> [String]
randomFoldTables textsRead randomFold =
    [ "the filling so far, by the text read: "
        <> randomTableOn (randomSoFar randomFold) textsRead
    , "the rejection, by the text read: "
        <> randomTableOn (randomRejected randomFold) textsRead
    , "the end, by the text read: "
        <> randomTableOn (randomEnded randomFold) textsRead
    ]

-- | The fold, except that it rejects with the reason whatever it has read.
-- Its other outputs are the fold's. Each chunk costs O(1) more than it
-- costs the fold.
rejectingAlways :: Text -> FillingFold filling -> FillingFold filling
rejectingAlways reason holeFold =
    holeFold
        { fillingRejected = Just reason
        , foldMore = rejectingAlways reason . foldMore holeFold
        }

-- | The fold of 'randomFoldOf', made to keep its fillings
-- (@def:keeps-fillings@ in the metatheory): once a prefix of the text read
-- shows a filling, it doesn't reject, and an end hands back only a suffix
-- of the text after the longest such prefix: the drawn text when it is one,
-- and otherwise the last characters of the text after that prefix. The
-- drawn text is hardly ever such a suffix, so without this a fold would
-- hardly ever end once it shows a filling. It need not be lawful. The
-- change leaves a fold that keeps its fillings as it is, so every such fold
-- shows what one of these shows after each text read whole. It costs what
-- 'promisingRandomFoldOf' costs.
keepingRandomFoldOf :: RandomFold -> FillingFold Text
keepingRandomFoldOf = promisingRandomFoldOf Left

-- | The fold of 'randomFoldOf', made to hold its fillings
-- (@def:holds-fillings@ in the metatheory): changed as
-- 'keepingRandomFoldOf' changes it, and once a prefix of the text read
-- shows a filling, a reason is shown as a filling (its text) unless the
-- fold has ended. It need not be lawful. The change leaves a fold that
-- holds its fillings as it is, so every such fold shows what one of these
-- shows after each text read whole. It costs what 'promisingRandomFoldOf'
-- costs.
holdingRandomFoldOf :: RandomFold -> FillingFold Text
holdingRandomFoldOf = promisingRandomFoldOf Right

-- | The fold of 'randomFoldOf', made to keep its fillings, with the whole
-- reading it shows for a drawn reason once a shorter prefix shows a
-- filling and the fold has not ended: the reason still ('Left'), or its
-- text as a filling ('Right'). Each output after n characters costs
-- O(n²): a call of the filling function and of the end's at each prefix.
promisingRandomFoldOf
    :: (Text -> Either Text Text) -> RandomFold -> FillingFold Text
promisingRandomFoldOf shownForReason randomFold =
    foldByTextRead (fst3 . shownAt) rejectedAt (snd3 . shownAt) ""
  where
    -- The drawn rejection, unless a prefix shows a filling.
    rejectedAt :: Text -> Maybe Text
    rejectedAt textRead = case thd3 (shownAt textRead) of
        Just _ -> Nothing
        Nothing -> applyRandom (randomRejected randomFold) textRead

    -- What the fold shows at the text read, its rejection apart: its whole
    -- reading, its end, and the length of the longest prefix that shows a
    -- filling. A walk over the prefixes, shortest first, since a filling
    -- shown for a reason counts for the longer ones.
    shownAt :: Text -> (Either Text Text, Maybe (Text, Text), Maybe Int)
    shownAt textRead =
        foldl'
            (\(_, _, fillingLength) -> shownAtPrefix fillingLength)
            (shownAtPrefix Nothing "")
            (drop 1 (DT.inits textRead))

    -- What 'shownAt' gives at a prefix, from the length of the longest
    -- shorter prefix that shows a filling.
    shownAtPrefix
        :: Maybe Int
        -> Text
        -> (Either Text Text, Maybe (Text, Text), Maybe Int)
    shownAtPrefix shorterLength prefix =
        (readingShown, endShown, longestWith readingShown)
      where
        -- The drawn whole reading, and the one shown.
        readingDrawn, readingShown :: Either Text Text
        readingDrawn = applyRandom (randomSoFar randomFold) prefix
        readingShown = case (readingDrawn, shorterLength, endShown) of
            (Left reason, Just _, Nothing) -> shownForReason reason
            _ -> readingDrawn

        -- The drawn end, trimmed to what it may hand back.
        endShown :: Maybe (Text, Text)
        endShown =
            trimmedEnd <$> applyRandom (randomEnded randomFold) prefix

        -- An end as it is, or, once a prefix shows a filling, one that
        -- hands back a suffix of the text after the longest such prefix:
        -- the drawn text when it is one, and otherwise as many characters
        -- as it has, counted modulo how many lengths there are.
        trimmedEnd :: (Text, Text) -> (Text, Text)
        trimmedEnd end@(filling, handedBack) = case longestWith readingDrawn of
            Just fillingLength
                | not (handedBack `DT.isSuffixOf` textAfterFilling) ->
                    (filling, DT.takeEnd lengthAllowed textAfterFilling)
              where
                -- The text after the longest prefix that shows a filling.
                textAfterFilling :: Text
                textAfterFilling = DT.drop fillingLength prefix

                -- How many characters the trimmed end hands back.
                lengthAllowed :: Int
                lengthAllowed =
                    DT.length handedBack
                        `mod` (DT.length textAfterFilling + 1)
            _ -> end

        -- The length of the longest prefix that shows a filling, this one
        -- included, with the given whole reading.
        longestWith :: Either Text Text -> Maybe Int
        longestWith reading
            | isRight reading = Just (DT.length prefix)
            | otherwise = shorterLength

-- | The fold whose outputs are the given functions of all the text it has
-- read, having read the given text: its filling so far, its rejection and
-- its end. Each output is computed only when it is looked at.
foldByTextRead
    :: (Text -> Either Text Text)
    -> (Text -> Maybe Text)
    -> (Text -> Maybe (Text, Text))
    -> Text
    -> FillingFold Text
foldByTextRead soFarOf rejectedOf endedOf textRead =
    FillingFold
        { fillingSoFar = soFarOf textRead
        , fillingRejected = rejectedOf textRead
        , fillingEnded = endedOf textRead
        , foldMore = \moreText ->
            foldByTextRead
                soFarOf
                rejectedOf
                endedOf
                (textRead <> moreText)
        }

-- | A fold's outputs as random functions of the chunks it has read, in
-- reverse: its filling so far, its rejection and its end. Every fold shows
-- what one of these shows after every list of chunks; the fold it gives
-- ('randomChunksFoldOf') need not be lawful, and may depend on how its
-- text was cut, unlike a 'RandomFold'.
data RandomChunksFold = RandomChunksFold
    { chunksSoFar :: RandomFunction [Text] (Either Text Text)
    -- ^ The filling so far, or why there is none, by the chunks read.
    , chunksRejected :: RandomFunction [Text] (Maybe Text)
    -- ^ Why the fold rejects, if it does, by the chunks read.
    , chunksEnded :: RandomFunction [Text] (Maybe (Text, Text))
    -- ^ The filling and the text handed back, if the fold has ended, by
    -- the chunks read.
    }
    deriving (Show)

-- | Random functions for each output.
instance Arbitrary RandomChunksFold where
    arbitrary = RandomChunksFold <$> arbitrary <*> arbitrary <*> arbitrary

-- | The fold whose outputs are the random functions' values at the chunks
-- it has read, in reverse. Reading a chunk costs its length, and each
-- output one call of a random function on the chunks read.
randomChunksFoldOf :: RandomChunksFold -> FillingFold Text
randomChunksFoldOf randomFold = afterChunks []
  where
    -- The fold, having read the chunks, in reverse.
    afterChunks :: [Text] -> FillingFold Text
    afterChunks chunksRead =
        FillingFold
            { fillingSoFar = applyRandom (chunksSoFar randomFold) chunksRead
            , fillingRejected =
                applyRandom (chunksRejected randomFold) chunksRead
            , fillingEnded = applyRandom (chunksEnded randomFold) chunksRead
            , foldMore = \chunk -> afterChunks (chunk : chunksRead)
            }

-- | The tables of a random fold's functions of the chunks read, at the
-- lists of chunks given, each in reading order. A table shows each list
-- last chunk first, as the functions take it.
randomChunksFoldTables :: [[Text]] -> RandomChunksFold -> [String]
randomChunksFoldTables chunkLists randomFold =
    [ "the filling so far, by the chunks read, last first: "
        <> randomTableOn (chunksSoFar randomFold) chunksRead
    , "the rejection, by the chunks read, last first: "
        <> randomTableOn (chunksRejected randomFold) chunksRead
    , "the end, by the chunks read, last first: "
        <> randomTableOn (chunksEnded randomFold) chunksRead
    ]
  where
    -- The lists of chunks read, as the functions take them.
    chunksRead :: [[Text]]
    chunksRead = map reverse chunkLists

-- | The index's fold in @holeFolds@, read in step with the index's random
-- fold in @afterEnd@: after each text read it shows the hole's fold's
-- outputs, until that fold rejects or ends, and the random fold's
-- everywhere else: before the first text read, in the reading and the end
-- of a rejected fold, in the reading of an ended one, and in every fold
-- after either. A rejection or an end is the hole's fold's. So the two
-- agree until they end (@FoldsAgreeUntilEnded@ in the Rocq model), and
-- differ wherever a matcher must not look. Each text read costs one step
-- of both folds.
agreeingUntilEnded
    :: RandomFunction HoleIndex RandomChunksFold
    -> (HoleIndex -> FillingFold Text)
    -> HoleIndex
    -> FillingFold Text
agreeingUntilEnded afterEnd holeFolds index =
    otherFold{foldMore = readOn otherFold (holeFolds index)}
  where
    -- The index's random fold, before it reads anything.
    otherFold :: FillingFold Text
    otherFold = randomChunksFoldOf (applyRandom afterEnd index)

    -- Both folds read the text. While the hole's fold reads on, the result
    -- is that fold, reading on in step; past its rejection or its end, it is
    -- the random fold, with the hole's fold's rejection or end.
    readOn :: FillingFold Text -> FillingFold Text -> Text -> FillingFold Text
    readOn otherSoFar holeSoFar text =
        case (fillingRejected holeNow, fillingEnded holeNow) of
            (Just reason, _) -> otherNow{fillingRejected = Just reason}
            (Nothing, Just ended) ->
                otherNow{fillingRejected = Nothing, fillingEnded = Just ended}
            (Nothing, Nothing) -> holeNow{foldMore = readOn otherNow holeNow}
      where
        -- The two folds after the text.
        otherNow, holeNow :: FillingFold Text
        otherNow = foldMore otherSoFar text
        holeNow = foldMore holeSoFar text

-- | A fold whose reason, once it has rejected, is the reason it rejected
-- with, followed by all the text read. Only its reasons change, and they
-- depend only on the text read, so it is lawful and keeps its fillings
-- when the given fold is and does. Looking at a reason costs O(n) for n
-- characters read.
growingReasons :: forall filling. FillingFold filling -> FillingFold filling
growingReasons = readingFrom []
  where
    -- The fold, with the chunks read so far, in reverse.
    readingFrom :: [Text] -> FillingFold filling -> FillingFold filling
    readingFrom chunksRead holeFold = case fillingRejected holeFold of
        Just reason ->
            FillingFold
                { fillingSoFar = Left grownReason
                , fillingRejected = Just grownReason
                , fillingEnded = Nothing
                , foldMore = more
                }
          where
            -- The reason, followed by all the text read.
            grownReason :: Text
            grownReason = reason <> " after " <> DT.concat (reverse chunksRead)
        Nothing -> holeFold{foldMore = more}
      where
        -- The fold after reading a chunk.
        more :: Text -> FillingFold filling
        more chunk = readingFrom (chunk : chunksRead) (foldMore holeFold chunk)

-- | A lawful fold over 'Text' fillings, as random functions of all the
-- text it has read: its whole reading, and whether it stops there. Every
-- lawful fold shows what one of these shows after every text
-- (@lem:text-read-folds@ in the metatheory).
data RandomLawfulFold = RandomLawfulFold
    { lawfulReading :: RandomFunction Text (Either Text Text)
    -- ^ The whole reading, or why there is none, by the text read.
    , lawfulStop :: RandomFunction Text LawfulStop
    -- ^ Whether the fold stops at the text read, and how.
    }
    deriving (Show)

-- | Random functions for both. How often the stop reads on is drawn once
-- for the fold, so that folds differ in how far they read: half the time 8
-- times for each rejection and each end, so that folds read several
-- characters before they stop; otherwise a number from 0 up to the size,
-- of random binary magnitude ('atRandomSize'), so that some folds stop at
-- every text and reject again and again, and others read on through most
-- of a long text and stop late. The stop at each text is then drawn on its
-- own, from that weight.
instance Arbitrary RandomLawfulFold where
    arbitrary = do
        readsOnWeight <- oneof [pure 8, atRandomSize getSize]
        RandomLawfulFold
            <$> arbitrary
            <*> genRandomFunction (genLawfulStop readsOnWeight)

-- | Whether a fold by the text read stops at a text. Only the shortest
-- prefix at which it stops decides how; at a longer text, a rejection
-- gives the rejected fold's reason, and nothing else counts.
data LawfulStop
    = -- | It reads on.
      LawfulReadsOn
    | -- | It rejects, for this reason.
      LawfulRejects Text
    | -- | It ends at one of the text's prefixes whose whole reading is a
      -- filling, shortest first: the one at this position, counted
      -- modulo how many there are. With no such prefix, it reads on.
      LawfulEnds Int
    deriving (Show)

-- | A stop that reads on the given number of times for each rejection and
-- each end: a rejection's reason of any characters, an end's position any
-- 'Int'. At 0, every text stops the fold. A negative weight is an error
-- ('frequency').
genLawfulStop :: Int -> Gen LawfulStop
genLawfulStop readsOnWeight =
    frequency
        [ (readsOnWeight, pure LawfulReadsOn)
        , (1, LawfulRejects <$> genAnyText)
        , (1, LawfulEnds <$> arbitrary)
        ]

-- | Which folds by the text read: every lawful fold; only those that keep
-- their fillings (@def:keeps-fillings@ in the metatheory): once a fold
-- shows a filling, it never rejects, and never ends before that filling's
-- text; or only those that hold their fillings (@def:holds-fillings@):
-- they keep them, and once a fold shows a filling, it shows one until it
-- ends.
data TextReadFamily
    = -- | The stop as drawn: every lawful fold.
      EveryLawfulFold
    | -- | Once a prefix makes a filling, a stop ends at the longest such
      -- prefix, and a filling read past that end is shown as a reason.
      FillingsKept
    | -- | As 'FillingsKept', and from the first prefix that makes a filling
      -- until the fold stops, a reason is shown as a filling (its text):
      -- every lawful fold that holds its fillings
      -- (@lem:holding-text-read-folds@ in the metatheory).
      FillingsHeld

-- | Whether the folds of a family keep their fillings, so that a stop
-- after a filling ends at the longest prefix that makes one, and a
-- filling read past the end is shown as a reason.
keepsFillingsIn :: TextReadFamily -> Bool
keepsFillingsIn EveryLawfulFold = False
keepsFillingsIn FillingsKept = True
keepsFillingsIn FillingsHeld = True

-- | The fold of a 'RandomLawfulFold' (a fold by the text read): what
-- 'textReadOutputs' gives for every lawful fold at all the text it has
-- read. Each output after n characters costs O(n²): a call of each
-- random function at each prefix, each as long as its prefix.
lawfulFoldOf :: RandomLawfulFold -> FillingFold Text
lawfulFoldOf = textReadFoldOf EveryLawfulFold

-- | The fold by the text read that keeps its fillings, from the random
-- functions of a 'RandomLawfulFold': what 'textReadOutputs' gives for
-- 'FillingsKept'. Every lawful fold that keeps its fillings shows what
-- one of these shows after every text (@lem:keeping-text-read-folds@ in
-- the metatheory). It costs what 'lawfulFoldOf' costs.
keepingFoldOf :: RandomLawfulFold -> FillingFold Text
keepingFoldOf = textReadFoldOf FillingsKept

-- | The fold by the text read that holds its fillings, from the random
-- functions of a 'RandomLawfulFold': what 'textReadOutputs' gives for
-- 'FillingsHeld'. Every lawful fold that holds its fillings shows what
-- one of these shows after every text (@lem:holding-text-read-folds@ in
-- the metatheory). It costs what 'lawfulFoldOf' costs.
heldFoldOf :: RandomLawfulFold -> FillingFold Text
heldFoldOf = textReadFoldOf FillingsHeld

-- | The fold of a 'RandomLawfulFold' in a family: what 'textReadOutputs'
-- gives at all the text it has read.
textReadFoldOf :: TextReadFamily -> RandomLawfulFold -> FillingFold Text
textReadFoldOf family lawfulFold =
    foldByTextRead
        (fst3 . outputsAt)
        (snd3 . outputsAt)
        (thd3 . outputsAt)
        ""
  where
    -- What the fold shows having read a text.
    outputsAt
        :: Text -> (Either Text Text, Maybe Text, Maybe (Text, Text))
    outputsAt =
        textReadOutputs
            family
            (applyRandom (lawfulReading lawfulFold))
            (applyRandom (lawfulStop lawfulFold))

-- | The tables of a random lawful fold's functions at every prefix of each
-- text read given: the fold's outputs at a text look at each of its
-- prefixes.
lawfulFoldTables :: [Text] -> RandomLawfulFold -> [String]
lawfulFoldTables texts lawfulFold =
    [ "the whole reading, by the text read: "
        <> randomTableOn (lawfulReading lawfulFold) (allPrefixes texts)
    , "the stop, by the text read: "
        <> randomTableOn (lawfulStop lawfulFold) (allPrefixes texts)
    ]

-- | Where the chunk machine of a random lawful fold has got to: the text
-- it has read, or the shortest prefix of it whose stop rejects, with the
-- reason. Its states are the texts read, up to the first rejection, so
-- that its step reads in turn and a rejected state stays as it is.
data ChunkMachineState
    = -- | No prefix of the text read, which this is, rejects.
      ChunkMachineReading Text
    | -- | This prefix of the text read is the shortest whose stop
      -- rejects, for this reason.
      ChunkMachineRejected Text Text
    deriving (Show)

-- | The fold that 'foldChunks' builds from the chunk machine of a random
-- lawful fold. The machine's step is 'chunkMachineStep', each state makes
-- the fold's whole reading of its text ('chunkMachineResult'), and a
-- state is rejected at the shortest prefix whose stop rejects
-- ('chunkMachineRejection'); the stops that end are read as reading on.
-- Its step reads in turn and a rejected state stays as it is, so the fold
-- is lawful and shows the fold of the machine
-- (@lem:chunk-machine-folds@ in the metatheory). Every such machine
-- shows what one of these shows: what the fold of a machine shows depends
-- only on the result and the rejection of the state after each text,
-- and a random lawful fold's whole reading and stop are any functions of
-- the text read. A chunk of m characters after n costs m calls of the
-- stop, on texts of up to n + m characters.
chunkMachineFoldOf :: RandomLawfulFold -> FillingFold Text
chunkMachineFoldOf lawfulFold =
    foldChunks
        (chunkMachineStep lawfulFold)
        (chunkMachineResult lawfulFold)
        chunkMachineRejection
        (chunkMachineStart lawfulFold)

-- | The chunk machine's first state: rejected if the stop at the empty
-- text rejects.
chunkMachineStart :: RandomLawfulFold -> ChunkMachineState
chunkMachineStart lawfulFold =
    fromMaybe (ChunkMachineReading "") (chunkMachineRejectedAt lawfulFold "")

-- | The chunk machine's step: a rejected state stays as it is; otherwise
-- it is rejected at the shortest of the new prefixes the chunk adds whose
-- stop rejects, and with none, it has read the chunk. On an empty chunk,
-- which 'foldChunks' never steps on and the hypotheses on its step leave
-- free, it rejects with the reason @an empty chunk@, so that a fold that
-- steps on one shows something else.
chunkMachineStep
    :: RandomLawfulFold -> ChunkMachineState -> Text -> ChunkMachineState
chunkMachineStep _ rejected@(ChunkMachineRejected _ _) _ = rejected
chunkMachineStep lawfulFold (ChunkMachineReading textRead) chunk
    | DT.null chunk = ChunkMachineRejected textRead "an empty chunk"
    | otherwise =
        fromMaybe
            (ChunkMachineReading textAfter)
            ( listToMaybe
                ( mapMaybe
                    (chunkMachineRejectedAt lawfulFold)
                    (drop (DT.length textRead + 1) (DT.inits textAfter))
                )
            )
  where
    -- The text read, with the chunk.
    textAfter :: Text
    textAfter = textRead <> chunk

-- | The chunk machine's state rejected at a text, if the stop there
-- rejects.
chunkMachineRejectedAt :: RandomLawfulFold -> Text -> Maybe ChunkMachineState
chunkMachineRejectedAt lawfulFold text =
    case applyRandom (lawfulStop lawfulFold) text of
        LawfulRejects reason -> Just (ChunkMachineRejected text reason)
        LawfulReadsOn -> Nothing
        LawfulEnds _ -> Nothing

-- | What a chunk machine's state makes: the fold's whole reading of its
-- text, or of its rejected prefix.
chunkMachineResult
    :: RandomLawfulFold -> ChunkMachineState -> Either Text Text
chunkMachineResult lawfulFold (ChunkMachineReading textRead) =
    applyRandom (lawfulReading lawfulFold) textRead
chunkMachineResult lawfulFold (ChunkMachineRejected rejectedPrefix _) =
    applyRandom (lawfulReading lawfulFold) rejectedPrefix

-- | Why a chunk machine's state is rejected, if it is.
chunkMachineRejection :: ChunkMachineState -> Maybe Text
chunkMachineRejection (ChunkMachineReading _) = Nothing
chunkMachineRejection (ChunkMachineRejected _ reason) = Just reason

-- | Each prefix of the text, shortest first, with the chunk machine's
-- state after it, read whole: n + 1 of them for n characters. The states
-- come from stepping one character at a time, which, since the step reads
-- in turn, gives the same results and rejections as stepping each prefix
-- whole, at O(n) calls of the stop instead of O(n²).
chunkMachinePrefixStates
    :: RandomLawfulFold -> Text -> NE.NonEmpty (Text, ChunkMachineState)
chunkMachinePrefixStates lawfulFold text =
    NE.zip
        (DT.initsNE text)
        ( NE.scanl
            ( \state character ->
                chunkMachineStep lawfulFold state (DT.singleton character)
            )
            (chunkMachineStart lawfulFold)
            (DT.unpack text)
        )

-- | What a fold by the text read in a family shows having read a text,
-- given its whole reading and its stop at each text: as 'observeFold'
-- gives it. Until the shortest prefix at which it stops: its whole
-- reading, neither rejected nor ended. If that prefix rejects: rejected,
-- with the text's own reason if its stop gives one, and otherwise the
-- first; its whole reading is the reading's reason, or the rejection's
-- when the reading is a filling. If that prefix ends at the prefix its
-- stop picks ('firstStopOf' says which, for the family): ended with that
-- prefix's filling, handing back the rest of the text; its whole reading
-- is the text's reading, which for a family that keeps its fillings is
-- shown as a reason when the fold has read past its end. Until it stops,
-- a fold of 'FillingsHeld' shows a reason as a filling once a prefix has
-- made one ('firstStopOf').
textReadOutputs
    :: TextReadFamily
    -> (Text -> Either Text Text)
    -> (Text -> LawfulStop)
    -> Text
    -> (Either Text Text, Maybe Text, Maybe (Text, Text))
textReadOutputs family readingOf stopOf textRead =
    case firstStopOf family readingOf stopOf textRead of
        NeverStops readingShown -> (readingShown, Nothing, Nothing)
        FirstRejects firstReason ->
            ( either Left (const (Left reasonNow)) (readingOf textRead)
            , Just reasonNow
            , Nothing
            )
          where
            -- The text's own reason, if its stop gives one.
            reasonNow :: Text
            reasonNow = case stopOf textRead of
                LawfulRejects textReason -> textReason
                _ -> firstReason
        FirstEnds filling lengthBeforeEnd ->
            (shownReading, Nothing, Just (filling, handedBack))
          where
            -- The text read past the end.
            handedBack :: Text
            handedBack = DT.drop lengthBeforeEnd textRead

            -- The whole reading the fold shows. A fold that keeps its
            -- fillings can't show a filling past its end: it would have
            -- to end at that filling's text or later.
            shownReading :: Either Text Text
            shownReading
                | keepsFillingsIn family
                , not (DT.null handedBack) =
                    either Left Left (readingOf textRead)
                | otherwise = readingOf textRead

-- | Where a fold by the text read first stops on a text.
data FirstStop
    = -- | No prefix of the text stops it; the whole reading it shows at
      -- the text.
      NeverStops (Either Text Text)
    | -- | The shortest prefix that stops it rejects, for this reason.
      FirstRejects Text
    | -- | The shortest prefix that stops it ends, with this filling,
      -- after this many characters of the text.
      FirstEnds Text Int

-- | Where a fold by the text read in a family first stops on a text,
-- walking its prefixes shortest first. For a family that keeps its
-- fillings, a prefix at which the drawn stop rejects or ends, once some
-- prefix so far makes a filling, ends at the longest such prefix. For
-- 'FillingsHeld', a prefix after one that makes a filling, at which the
-- drawn stop reads on, shows a reason as a filling, so the fold shows a
-- filling until it stops, and the end is at the longest prefix before the
-- stop, or the stop's own prefix if it makes a filling. O(n) calls of each
-- function for a text of n characters.
firstStopOf
    :: TextReadFamily
    -> (Text -> Either Text Text)
    -> (Text -> LawfulStop)
    -> Text
    -> FirstStop
firstStopOf family readingOf stopOf textRead =
    go [] 0 (0, "") (zip [1 ..] (drop 1 (DT.inits textRead)))
  where
    -- The walk over the prefixes, from the given one, with the fillings of
    -- the shorter ones (longest first, each with its prefix's length), their
    -- number, and the longer prefixes.
    go :: [(Text, Int)] -> Int -> (Int, Text) -> [(Int, Text)] -> FirstStop
    go fillingsBefore countBefore (prefixLength, prefix) longerPrefixes =
        case stopOf prefix of
            drawnStop
                | keepsFillingsIn family
                , stopsHere drawnStop
                , (filling, lengthBeforeEnd) : _ <- fillings ->
                    FirstEnds filling lengthBeforeEnd
            LawfulRejects reason -> FirstRejects reason
            LawfulEnds position
                -- The count is checked first: 'mod' by 0 would crash.
                | fillingCount > 0
                , (filling, lengthBeforeEnd) : _ <- fillingsFrom position ->
                    FirstEnds filling lengthBeforeEnd
            _ -> case longerPrefixes of
                [] -> NeverStops readingShown
                nextPrefix : laterPrefixes ->
                    go fillings fillingCount nextPrefix laterPrefixes
      where
        -- The whole reading the fold shows at this prefix, if it reads on
        -- there.
        readingShown :: Either Text Text
        readingShown = case family of
            FillingsHeld
                | countBefore > 0
                , not (stopsHere (stopOf prefix)) ->
                    Right (either id id (readingOf prefix))
            _ -> readingOf prefix

        -- The fillings of the prefixes up to this one, longest first, and
        -- how many there are.
        fillings :: [(Text, Int)]
        fillingCount :: Int
        (fillings, fillingCount) = case readingShown of
            Right filling ->
                ((filling, prefixLength) : fillingsBefore, countBefore + 1)
            Left _ -> (fillingsBefore, countBefore)

        -- The fillings from the one at a position, counted shortest first
        -- and modulo their number, to the shortest. Needs a filling.
        fillingsFrom :: Int -> [(Text, Int)]
        fillingsFrom position =
            drop (fillingCount - 1 - position `mod` fillingCount) fillings

        -- Whether a drawn stop rejects or ends, rather than reading on.
        stopsHere :: LawfulStop -> Bool
        stopsHere LawfulReadsOn = False
        stopsHere _ = True

-- | Match the pieces in turn with each hole's fold, without ending the
-- input.
feedPieces
    :: (HoleIndex -> FillingFold Text)
    -> HExp Text Text
    -> [Text]
    -> IncResult Text Text
feedPieces holeFold schema [] = matchIncrementalWith schema holeFold ""
feedPieces holeFold schema (firstPiece : laterPieces) =
    foldl feedIncremental started laterPieces
  where
    -- The result of the first piece.
    started :: IncResult Text Text
    started = matchIncrementalWith schema holeFold firstPiece

-- | Match the pieces in turn with each hole's fold, then end the input.
feedAll
    :: (HoleIndex -> FillingFold Text)
    -> HExp Text Text
    -> [Text]
    -> IncResult Text Text
feedAll holeFold schema pieces =
    finishIncremental (feedPieces holeFold schema pieces)

-- | Each index read by the delimited folds given, or by the fold the
-- function gives it, if it gives one.
delimitedOrRandom
    :: (HoleIndex -> FillingFold Text)
    -> RandomFunction HoleIndex (Maybe (FillingFold Text))
    -> HoleIndex
    -> FillingFold Text
delimitedOrRandom delimitedHoleFolds randomFolds index =
    fromMaybe (delimitedHoleFolds index) (applyRandom randomFolds index)

-- | The table of a random choice of fold for each hole, at the schema's
-- empty holes, whose folds the match calls.
holeChoiceTables
    :: (Show choice)
    => RandomFunction HoleIndex choice
    -> HExp Text Text
    -> [String]
holeChoiceTables holeChoices expSchema =
    [ "the fold, by the hole: "
        <> randomTableOn holeChoices (emptyHoles expSchema)
    ]

-- | Which fold a random choice gives a hole: the delimited one, or a random
-- one; @randomFold@ is the type the random fold is drawn as. A random
-- fold's own functions aren't tabulated: the texts it reads depend on
-- where the match puts its hole.
describeRandomFold :: Maybe randomFold -> String
describeRandomFold = maybe "the delimited fold" (const "a random fold")

-- | A schema the public API builds, a random filling for each empty hole,
-- and the schema's rendering with them.
genReachableRendering :: Gen (HExp Text Text, [(HoleIndex, Text)], Text)
genReachableRendering = do
    expSchema <- genReachable
    placeholderOf <- arbitrary
    let
        -- The random filling of each hole.
        fillingOf :: HoleIndex -> Text
        fillingOf = applyRandom placeholderOf
    pure
        ( expSchema
        , [(hole, fillingOf hole) | hole <- emptyHoles expSchema]
        , renderWith FilledAsPlugged fillingOf expSchema
        )

-- | Where a match's input comes from.
data MatchInputSource
    = -- | A prefix of the schema's rendering followed by any text.
      InputFromRendering
    | -- | Any text: literals that don't match are reached too.
      InputAnyText
    deriving (Eq, Show)

-- | A match on a schema: its input in pieces, a fold for each hole, and
-- whether the end of input follows the last piece. A record, so that no
-- two fields of one type can be swapped.
data MatchRun = MatchRun
    { expRunSchema :: HExp Text Text
    -- ^ The schema matched.
    , runInputSource :: MatchInputSource
    -- ^ Where the input comes from.
    , runPieces :: [Text]
    -- ^ The input, cut at random points, empty pieces included: an empty
    -- piece ends the input, and later pieces are input after its end.
    , runFolds :: RandomFunction HoleIndex (Maybe RandomChunksFold)
    -- ^ Each hole's fold: the delimited one ('Nothing'), or a random one,
    -- which may depend on how its text was cut.
    , runFinished :: Bool
    -- ^ Whether the end of input is signalled after the last piece.
    }
    deriving (Show)

-- | A match on the schema, given its rendering. Three times in four, the
-- input is a random prefix of the rendering followed by any text;
-- otherwise it is any text. It is cut at random points, empty pieces
-- included ('genSplits'), so that the input may end before its last piece.
-- Each hole is read by a random fold, or by its delimited fold; in half
-- the runs every hole is read by its delimited fold. Half the runs are
-- finished after their last piece.
genMatchRun :: HExp Text Text -> Text -> Gen MatchRun
genMatchRun expSchema renderedText = do
    inputSource <-
        frequency [(3, pure InputFromRendering), (1, pure InputAnyText)]
    inputText <- case inputSource of
        InputFromRendering -> do
            textAfter <- arbitrary
            let
                -- The rendering, then any text.
                fullText :: Text
                fullText = renderedText <> textAfter
            (`DT.take` fullText) <$> choose (0, DT.length fullText)
        InputAnyText -> arbitrary
    pieces <- genSplits inputText
    -- Random folds fail most matches early. The delimited folds alone are
    -- a branch where matches fill holes and stay partial often enough to
    -- cover.
    holeFolds <-
        oneof
            [ arbitrary
            , (Nothing <$) <$> arbitrary @(RandomFunction HoleIndex ())
            ]
    finished <- arbitrary
    pure
        MatchRun
            { expRunSchema = expSchema
            , runInputSource = inputSource
            , runPieces = pieces
            , runFolds = holeFolds
            , runFinished = finished
            }

-- | Smaller matches on any schema: the schema shrunk, or the pieces. The
-- input of a smaller match comes from no rendering any more.
shrinkMatchRun :: MatchRun -> [MatchRun]
shrinkMatchRun run =
    [ anyTextRun{expRunSchema = expShrunk}
    | expShrunk <- shrinkSchema (expRunSchema run)
    ]
        <> [ anyTextRun{runPieces = piecesShrunk}
           | piecesShrunk <- shrink (runPieces run)
           ]
  where
    -- The run, with its input labelled as any text.
    anyTextRun :: MatchRun
    anyTextRun = run{runInputSource = InputAnyText}

-- | The run's result: its pieces fed in turn, then finished if the run
-- says so. Each hole is read by the delimited folds given, or by its
-- random fold, if the run gives it one.
matchRunResult
    :: (HoleIndex -> FillingFold Text) -> MatchRun -> IncResult Text Text
matchRunResult delimitedHoleFolds run =
    (if runFinished run then feedAll else feedPieces)
        (matchRunFolds delimitedHoleFolds run)
        (expRunSchema run)
        (runPieces run)

-- | The fold of each hole in the run: the delimited folds given, or the
-- hole's random fold, if the run gives it one.
matchRunFolds
    :: (HoleIndex -> FillingFold Text)
    -> MatchRun
    -> HoleIndex
    -> FillingFold Text
matchRunFolds delimitedHoleFolds run =
    delimitedOrRandom
        delimitedHoleFolds
        (fmap randomChunksFoldOf <$> runFolds run)

-- | The table of a run's choice of fold for each empty hole.
matchRunTables :: MatchRun -> [String]
matchRunTables run =
    holeChoiceTables (describeRandomFold <$> runFolds run) (expRunSchema run)

-- | Whether the run gives some empty hole of its schema a random fold.
runHasRandomFold :: MatchRun -> Bool
runHasRandomFold run =
    any (isJust . applyRandom (runFolds run)) (emptyHoles (expRunSchema run))

-- | A view of a match, with what it came from.
data MatchedView = MatchedView
    { matchedRun :: MatchRun
    -- ^ The match: its schema, input, folds and finish.
    , matchedResult :: IncResult Text Text
    -- ^ The result the view is taken from.
    , matchedKind :: ViewKind
    -- ^ Which view of the result.
    }
    deriving (Show)

-- | Where an expression of 'genWithViews' comes from.
data ViewOrigin
    = -- | Built by 'genReachable'.
      Reached
    | -- | A view of a match on a reachable schema.
      Matched MatchedView
    deriving (Show)

-- | The delimited folds of a schema's holes in a match of 'genWithViews'.
-- They forbid nothing: they are the branch that fills holes and leaves
-- them waiting for input, while the random folds reject.
viewMatchFolds :: HExp Text Text -> HoleIndex -> FillingFold Text
viewMatchFolds = delimitedFolds forbidNothing

-- | A reachable expression, or a view (schema or prefix) the matcher built
-- from one with an empty hole, with where it comes from. The match is
-- 'genMatchRun''s on the schema rendered with random fillings: any input
-- cut anywhere, empty pieces included, each hole read by any fold or by
-- its delimited fold, finished or not. Its schemas never have an
-- ambiguous first empty hole.
genWithViews :: Gen (ViewOrigin, HExp Text Text)
genWithViews =
    frequency [(1, (,) Reached <$> genReachable), (1, matcherView)]
  where
    -- A view of a match on a reachable schema.
    matcherView :: Gen (ViewOrigin, HExp Text Text)
    matcherView = do
        (expSchema, _, renderedText) <-
            genReachableRendering `suchThat` (readsAHole . fst3)
        run <- genMatchRun expSchema renderedText
        -- The prefix view twice as often: the schema view only fills
        -- holes the schema has, while the prefix view is built anew.
        kind <- frequency [(1, pure SchemaView), (2, pure PrefixView)]
        pure (viewOfRun kind run)

    -- Whether the match reads a hole: the schema has an empty hole, and
    -- its first one isn't ambiguous. Only empty holes are read by the
    -- folds, and a schema whose first empty hole is ambiguous fails there
    -- before any fold reads, so its views are the schema, or what comes
    -- before that hole: literals, and filled and plugged holes read as
    -- literals. "each index has one kind along the way" covers those.
    readsAHole :: HExp Text Text -> Bool
    readsAHole candidate =
        not (null (emptyHoles candidate))
            && not (firstEmptyAmbiguous candidate)

-- | Smaller cases of 'genWithViews': the expression shrunk, or the match it
-- is a view of, with the view of the same kind taken again.
shrinkWithViews
    :: (ViewOrigin, HExp Text Text) -> [(ViewOrigin, HExp Text Text)]
shrinkWithViews (Reached, expression) =
    (,) Reached <$> shrinkSchema expression
shrinkWithViews (Matched matchedView, _) =
    viewOfRun (matchedKind matchedView)
        <$> shrinkMatchRun (matchedRun matchedView)

-- | The view of the given kind of a match's result, with the match it comes
-- from.
viewOfRun :: ViewKind -> MatchRun -> (ViewOrigin, HExp Text Text)
viewOfRun kind run =
    ( Matched
        MatchedView
            { matchedRun = run
            , matchedResult = result
            , matchedKind = kind
            }
    , case kind of
        SchemaView -> incSchema result
        PrefixView -> incPrefix result
    )
  where
    -- The result of the match.
    result :: IncResult Text Text
    result = matchRunResult (viewMatchFolds (expRunSchema run)) run

-- | The table of the folds of the match an expression of 'genWithViews'
-- is a view of; none for a reachable expression.
viewOriginTables :: ViewOrigin -> [String]
viewOriginTables = maybe [] (matchRunTables . matchedRun) . matchedViewOf

-- | The match an expression of 'genWithViews' is a view of, if it is one.
matchedViewOf :: ViewOrigin -> Maybe MatchedView
matchedViewOf Reached = Nothing
matchedViewOf (Matched matchedView) = Just matchedView

-- | Whether the first empty hole of a schema, in the order of its
-- structure, is ambiguous: a match fails there before reading anything.
-- False for a schema with no empty hole. Linear in the structure, times
-- the number of empty holes for the membership tests.
firstEmptyAmbiguous :: HExp Text Text -> Bool
firstEmptyAmbiguous schema =
    case filter (`elem` emptyHoles schema) (occurrences schema) of
        firstEmpty : _ -> firstEmpty `elem` ambiguousHoles schema
        [] -> False

-- | Two empty holes next to each other in one run of the structure.
hasEmptyRun :: HExp Text Text -> Bool
hasEmptyRun = any snd . markedOccurrences

-- | The hole occurrences of an expression, in order, each marked with
-- whether it is empty and comes right after an empty hole in its run of
-- the structure. Reads the structure, not 'normalize', so that it can
-- check it.
markedOccurrences :: HExp Text Text -> [(HoleIndex, Bool)]
markedOccurrences expression@(HExp structure _) =
    concatMap (markRun . NE.toList) (holeRuns structure)
  where
    -- A run's holes, each marked; the first hole of a run never is.
    markRun :: [HoleIndex] -> [(HoleIndex, Bool)]
    markRun run =
        zip run (False : zipWith bothEmpty run (drop 1 run))

    -- Whether both holes are empty.
    bothEmpty :: HoleIndex -> HoleIndex -> Bool
    bothEmpty leftHole rightHole =
        all (`elem` emptyHoles expression) [leftHole, rightHole]

-- | The expression with every hole index renamed by the map, in the
-- structure and in each key of the props, and nothing else changed. On a
-- map one to one on the expression's indices it is a renaming whatever
-- the props hold: an index they leave undefined stays undefined, and one
-- they give two kinds keeps both. The specs' @rename@ rebuilds through the
-- public operations instead, so it drops an undefined hole and merges
-- indices as '+>' does; the two agree on a public expression and a
-- one-to-one map. Meant for one-to-one maps: keys that another map sends
-- to one index keep one entry, whichever 'NatMap.fromList' keeps. Linear
-- in the size of the expression, with a log factor for the props.
renameIndices
    :: forall text filling
     . (HoleIndex -> HoleIndex)
    -> HExp text filling
    -> HExp text filling
renameIndices
    renameIndex
    (HExp structure (MkHProps emptySet filledMap pluggedMap)) =
        HExp
            (renameStructure structure)
            ( MkHProps
                (NatSet.fromList (map renameIndex (NatSet.toAscList emptySet)))
                (renameKeys filledMap)
                (renameKeys pluggedMap)
            )
      where
        -- The structure with each index renamed; its texts are kept.
        renameStructure :: IHExp text -> IHExp text
        renameStructure (IChunk chunkText) = IChunk chunkText
        renameStructure (ICompose prefix holeRun afterNode) =
            ICompose
                prefix
                (fmap renameIndex holeRun)
                (renameStructure afterNode)

        -- A map of holes with each key renamed.
        renameKeys :: NatMap.NatMap filling -> NatMap.NatMap filling
        renameKeys holeMap =
            NatMap.fromList (NatMap.foldrWithKey renamedEntry [] holeMap)

        -- One entry of a map of holes, renamed, before the later ones.
        renamedEntry
            :: HoleIndex
            -> filling
            -> [(HoleIndex, filling)]
            -> [(HoleIndex, filling)]
        renamedEntry hole filling laterEntries =
            (renameIndex hole, filling) : laterEntries

-- | The kind of one hole index, read through the public API.
data Kind
    = -- | An empty hole.
      KEmpty
    | -- | A filled hole, with its filling.
      KFilled Text
    | -- | A plugged hole, with its filling.
      KPlugged Text
    | -- | An index the props leave undefined.
      KUndef
    deriving (Eq, Show)

-- | The kind of a hole index in the expression. Linear in the number of
-- empty holes, for the membership test.
kindOf :: HExp Text Text -> HoleIndex -> Kind
kindOf expression hole
    | hole `elem` emptyHoles expression = KEmpty
    | Just filling <- fillingInHole expression hole = KFilled filling
    | Just filling <- holePlug expression hole = KPlugged filling
    | otherwise = KUndef

-- | Whether the expression has a plugged hole.
hasPluggedHole :: HExp Text Text -> Bool
hasPluggedHole = not . null . pluggedHoles

-- | A change to the kinds the props give one hole, which no public
-- operation makes. @filling@ is the type of the fillings.
data KindChange filling
    = -- | Drop every kind of the hole: the props leave it undefined.
      Undefine
    | -- | Make the hole empty too, keeping its other kinds.
      AlsoEmpty
    | -- | Make the hole filled with the filling too.
      AlsoFilled filling
    | -- | Make the hole plugged with the filling too.
      AlsoPlugged filling
    deriving (Show)

-- | The expression with the kinds of one hole changed in its props; its
-- structure is kept. Logarithmic in the number of holes.
changeKind
    :: HoleIndex -> KindChange filling -> HExp text filling -> HExp text filling
changeKind
    hole
    kindChange
    (HExp structure (MkHProps emptySet filledMap pluggedMap)) =
        HExp structure $ case kindChange of
            Undefine ->
                MkHProps
                    (NatSet.delete hole emptySet)
                    (NatMap.delete hole filledMap)
                    (NatMap.delete hole pluggedMap)
            AlsoEmpty ->
                MkHProps (NatSet.insert hole emptySet) filledMap pluggedMap
            AlsoFilled filling ->
                MkHProps
                    emptySet
                    (NatMap.insert hole filling filledMap)
                    pluggedMap
            AlsoPlugged filling ->
                MkHProps
                    emptySet
                    filledMap
                    (NatMap.insert hole filling pluggedMap)
